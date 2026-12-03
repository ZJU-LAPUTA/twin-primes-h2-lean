"""Rebuild the published module graph from its included Lean sources."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
from graphlib import TopologicalSorter


ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT / "sources.json"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PARENT_SHA = "36040c796300cc58672c005aede48ab1f53e96452d6dbeafb179607fdccf6a7b"


def digest(p):
    h = hashlib.sha256()
    with p.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def modpath(name):
    return Path(*name.split("."))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--jobs", type=int, default=1, help="Number of independent compiler processes")
    ap.add_argument("--target", default="H2SplitWebsiteSolution", help="Module to build")
    ap.add_argument("--check-inputs", action="store_true", help="Validate all included source hashes and exit")
    ap.add_argument("--baseline", action="append", type=Path,
                    help="An existing pinned Lean library directory. Repeat for additional baseline packages.")
    ap.add_argument("--build-dir", type=Path, default=ROOT / "build")
    ap.add_argument("--reuse-from", action="append", type=Path, default=[],
                    help="Reuse only exact audited object hashes already installed in this library")
    ap.add_argument("--recompile", action="append", default=[],
                    help="Build this module from source even if a matching object is available")
    args = ap.parse_args()
    if args.jobs < 1:
        ap.error("--jobs must be positive")
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    sources = manifest["sources"]
    for n, row in sources.items():
        rel = modpath(n).with_suffix(".lean")
        if row["path"] != rel.as_posix() or digest(ROOT/"src"/rel) != row["sha256"]:
            raise ValueError(f"Source hash/path mismatch: {n}")
        for dep in row["imports"]:
            if dep not in sources and dep not in manifest["baseline"]:
                raise ValueError(f"Undeclared dependency {n} -> {dep}")
    if sources["OMAReductions.R_TwinPrimes_twin_primes_R2"]["sha256"] != PARENT_SHA:
        raise ValueError("Published parent differs from the verified upstream source")
    print(f"Validated {len(sources)} source files and all declared imports.", flush=True)
    if args.check_inputs:
        return
    if args.target not in sources:
        ap.error("Unknown target: "+args.target)
    wanted = set()
    def visit(n):
        if n not in wanted:
            wanted.add(n)
            for dep in sources[n]["imports"]:
                if dep in sources:
                    visit(dep)
    visit(args.target)
    predecessors = {n: [d for d in sources[n]["imports"] if d in wanted] for n in wanted}
    sched = TopologicalSorter(predecessors)
    sched.prepare()
    lean = shutil.which("lean")
    checker = shutil.which("leanchecker")
    if not lean or not checker:
        raise SystemExit("Lean 4.33.1 must be available on PATH together with leanchecker")
    version = subprocess.check_output([lean,"--version"],text=True).strip()
    if "version 4.33.1," not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError("Unexpected Lean build: "+version)
    if args.baseline:
        base = [p.resolve(strict=True) for p in args.baseline]
    else:
        lock = json.loads((ROOT/"lake-manifest.json").read_text(encoding="utf-8"))
        pins = {p["name"]:p["rev"] for p in lock["packages"]}
        for n, rev in manifest["baseline_revisions"].items():
            if pins.get(n) != rev:
                raise ValueError(f"Lake dependency {n} is not at the pinned revision")
        base = [Path(p).resolve() for p in os.environ.get("LEAN_PATH","").split(os.pathsep) if p]
    sysroot = Path(subprocess.check_output([lean,"--print-prefix"],text=True).strip()).resolve()
    for dep in manifest["baseline"]:
        rel = modpath(dep).with_suffix(".olean")
        if not any((p/rel).is_file() for p in [*base,sysroot/"lib/lean"]):
            raise ValueError(f"Baseline object missing: {dep}. Build the pinned upstream target first.")
    build = args.build_dir.resolve()
    lib = build/"lib"
    lib.mkdir(parents=True,exist_ok=True)
    logs = build/"logs"
    logs.mkdir(exist_ok=True)
    receipts = build/"receipts"
    receipts.mkdir(exist_ok=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[lib,*base])), LEAN_NUM_THREADS="1")
    approved={}
    roots=[p.resolve(strict=True) for p in args.reuse_from]
    if roots:
        graph=json.loads((ROOT/"audit/object-graph.json").read_text())
        approved=graph["modules"]
    from_source=set([args.target,*args.recompile])
    built_hashes={}
    def run(cmd, log, cwd):
        with log.open("w",encoding="utf-8") as out:
            code = subprocess.run(cmd, cwd=cwd, env=env, stdout=out, stderr=subprocess.STDOUT).returncode
        if code:
            raise RuntimeError(f"{cmd[0]} exited {code}. See {log}\n"+log.read_text(errors="replace")[-9000:])
    def build_one(n):
        obj = lib/modpath(n).with_suffix(".olean")
        obj.parent.mkdir(parents=True,exist_ok=True)
        receipt_path = receipts/(n+".json")
        prev = json.loads(receipt_path.read_text()) if receipt_path.is_file() else {}
        key = {"source": sources[n]["sha256"], "compiler":version,
               "imports":{d:built_hashes[d] for d in predecessors[n]}}
        outputs = prev.get("outputs",{})
        if prev.get("key") == key and outputs and all(
                (lib/p).is_file() and digest(lib/p) == sha for p,sha in outputs.items()):
            built_hashes[n]=outputs[obj.relative_to(lib).as_posix()]
            return
        reused=False
        if n not in from_source and n in approved and approved[n]["lean_sha256"]==sources[n]["sha256"]:
            expected=approved[n]["artifacts"]
            for base_lib in roots:
                pairs=[(base_lib/modpath(n).with_suffix(s),lib/modpath(n).with_suffix(s),h)
                       for s,h in expected.items()]
                if all(p.is_file() and digest(p)==h for p,_,h in pairs):
                    for p,q,_ in pairs:
                        # Private artifacts must never be overwritten through a link to a shared cache.
                        if q.exists():
                            q.unlink()
                        shutil.copyfile(p,q)
                    reused=True
                    break
        start = time.monotonic()
        if not reused:
            cmd = [lean,"-j","1","-o",str(obj),str(ROOT/"src"/sources[n]["path"])]
            run(cmd,logs/(n+".compile.log"),ROOT/"src")
        outputs = {p.relative_to(lib).as_posix():digest(p) for p in obj.parent.glob(obj.stem+".*")
                   if p.is_file() and p.name in {obj.name,obj.name+".private",obj.name+".server",obj.stem+".ir"}}
        if obj.relative_to(lib).as_posix() not in outputs:
            raise ValueError("Missing compiled output for "+n)
        receipt_path.write_text(json.dumps({"key":key,"outputs":outputs,"origin":"verified object" if reused else "source",
            "seconds":round(time.monotonic()-start,2)},indent=2)+"\n",encoding="utf-8")
        built_hashes[n]=outputs[obj.relative_to(lib).as_posix()]
        if not reused:
            print("built",n,flush=True)
    pending = {}
    ready = []
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while sched.is_active():
            ready.extend(sched.get_ready())
            while ready and len(pending)<args.jobs:
                n=ready.pop()
                pending[pool.submit(build_one,n)]=n
            done,_ = wait(pending,return_when=FIRST_COMPLETED)
            for job in done:
                job.result()
                sched.done(pending.pop(job))
    run([checker,"--verbose",args.target],logs/(args.target+".kernel.log"),ROOT/"src")
    if args.target in {"H2SplitWebsiteSolution","H2ExactStatementAudit"}:
        check = build/"H2ProofCheck.lean"
        check.write_text("import H2SplitWebsiteSolution\n"
                         "example : OMA.R_TwinPrimes_twin_primes_R2.H2 := OMA.solution\n"
                         "#print axioms OMA.solution\n",encoding="utf-8")
        report = logs/"H2ProofCheck.log"
        run([lean,"-j","1",str(check)],report,build)
        result = re.search(r"'OMA\.solution' depends on axioms:\s*\[([^\]]*)\]",report.read_text())
        if result is None:
            raise RuntimeError("Could not read OMA.solution's axiom report")
        axioms = {s.strip() for s in result[1].split(",") if s.strip()}
        if not axioms <= ALLOWED_AXIOMS:
            raise ValueError("Unexpected axioms: "+str(axioms-ALLOWED_AXIOMS))
        print("OMA.solution : OMA.R_TwinPrimes_twin_primes_R2.H2")
        print("Axioms:",", ".join(sorted(axioms)))
    print("Kernel replay passed:",args.target)


if __name__=="__main__":
    main()
