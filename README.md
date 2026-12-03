# The weighted three-prime bound, step R2.H2

The entry point is `OMA.solution : OMA.R_TwinPrimes_twin_primes_R2.H2` in `src/H2SplitWebsiteSolution.lean`. For all sufficiently large natural numbers X, the sum of log(p)/(2p) over the primes selected by the website is at most (1/4) log(log X). The theorem `H2ExactStatementAudit` restates the full predicate, weight, cutoff and quantifier from the public problem API and applies `OMA.solution` directly. The official reduction and its original attribution to Rahul Deora (@bluesky314) are preserved. [Public statement](https://lefttosolve.com/api/problems/TwinPrimes.twin_primes.R2.H2)

## Rebuild on Linux

Use Python 3.10 or later, git, the Lean toolchain manager elan, and enough disk space for the Mathlib cache and compiled proof. Run these commands from the extracted archive directory. The default build processes one module at a time. Each successful compilation writes a receipt with source and dependency hashes for subsequent runs on the same fixed baseline.

```sh
sha256sum -c SHA256SUMS
python3 rebuild.py --check-inputs
lake update
lake exe cache get
lake build @formal_conjectures/+FormalConjectures.Wikipedia.TwinPrimes
lake env python3 rebuild.py --target H2ExactStatementAudit
```

The toolchain is Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Lake pins Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The build first checks source hashes and resolves every import. It then compiles prerequisites in dependency order and replays the requested module with `leanchecker`. The final check verifies the type of `OMA.solution` and reads its transitive axiom list. Logs and compiler receipts appear under `build/`. The original multi-file build uses the Lean compiler and kernel directly. The competition applies additional rules to a single-file submission. [Competition protocol](https://lefttosolve.com/join)

When the fixed compiler and pinned baseline objects are already installed, the network setup above can be replaced with one `--baseline DIR` option for the Formal Conjectures build library and one per Mathlib/dependency build library. Every DIR must be a Lean import root. `rebuild.py` uses the package’s own freshly built module directory first. `--reuse-from DIR` is an optional accelerator for users already holding the original checked proof objects. It accepts only the full set of companion files with the recorded hashes for the matching input source. The archive contains source code and verification evidence. A cold build compiles the provided modules from source.

On the original MicroDuck-Ubuntu research WSL installation, run the following Bash commands from the extracted directory for a cold build using its pinned baseline cache.

```bash
research_pin=/var/tmp/codex-twin-h2-01a23596
baseline_args=(--baseline /var/tmp/h2-modular-reproduction/baseline-only)
for dep in "$research_pin"/fc/.lake/packages/*/.lake/build/lib/lean; do
  baseline_args+=(--baseline "$dep")
done
PATH="$research_pin/lean-4.33.1-linux/bin:$PATH" python3 rebuild.py \
  --jobs 1 --target H2ExactStatementAudit "${baseline_args[@]}"
```

## Verification evidence

The 11 records in `audit/checks/` pair a source SHA-256 with an output SHA-256, compiler exit code, kernel exit code, and the transitive axiom list of each printed declaration. Both exits are zero for each recorded module. The complete axiom list for the final proof is `propext`, `Classical.choice`, and `Quot.sound`. The package’s lexical scan found zero explicit `sorry`, `admit`, or `axiom` tokens in the 1506 included modules after excluding comments and strings. The separately installed upstream `FormalConjectures.Wikipedia.TwinPrimes` problem file contains its official `sorry`. Its position and scope are recorded in `audit/explicit-placeholders.json`.

The source closure has 1506 modules and directly references 375 distinct baseline modules. An independent pass using Lean’s `readModuleData` matched the direct import sets in every source file to the import table in its compiled object. `audit/object-graph.json` records individual source and object hashes, additional object-part hashes where applicable, and the recorded imports. `audit/ReadObjectHeaders.lean` is the reader used in that check. The official reduction and both final proof modules were independently recompiled from these package sources against an isolated cache of 1,503 hash-verified module objects. The literal statement was then replayed with leanchecker and the final axiom report checked. See audit/isolated-test.json.

The proof-closure replay uses `Lean.Environment.replay`, the primitive used by the supplied Lean checker. It starts with just Mathlib and the official reduction, enumerates all 8,663 non-baseline declarations referenced by `OMA.solution` plus the literal website-statement audit, and reads their full constant descriptions. It checks for newly introduced axioms, unsafe or partial declarations, missing entries and name collisions before replaying the selected constants. Both final theorems must exist in the resulting kernel environment. The extraction procedure and dependency summary are in `audit/DeclClosure.lean` and `audit/final-dependencies.json`. After the source build, run the replay with the following command.

```sh
lake env sh -c 'export LEAN_PATH="$PWD/build/lib:$LEAN_PATH"; LEAN_NUM_THREADS=1 lean -j1 --run audit/ReplayClosure.lean audit/baseline.list audit/selection.tsv'
```

The kernel replay passed for all 8,664 declarations across 1,409 modules in 295.57 seconds. The two endpoint theorems were present in the resulting environment. The raw output and timing record are in audit/closure-replay.log and audit/closure-replay.json.

## Provenance

The exact reduction source in `src/OMAReductions/R_TwinPrimes_twin_primes_R2.lean` has SHA-256 `36040c796300cc58672c005aede48ab1f53e96452d6dbeafb179607fdccf6a7b`. It is the official source as published at repository revision `42d86a30dc685f00d3db5dc01463d5d909689943`. The original problem is imported through the pinned Formal Conjectures project. [Original reduction](https://github.com/lefttosolve2/open-math-agents/blob/42d86a30dc685f00d3db5dc01463d5d909689943/reductions/TwinPrimes.twin_primes.R2.lean)

The pinned Bombieri–Vinogradov release uses the same Lean toolchain and Mathlib commit as the website baseline. [Upstream toolchain](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/lean-toolchain) · [Upstream manifest](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/lake-manifest.json)

| Source | Included modules |
| --- | ---: |
| kimihiro64/bombieri-vinogradov | 820 |
| subfish-zhou/goldbach-lean | 384 |
| H2 research | 205 |
| kimihiro64/PrimeNumberTheoremAnd | 84 |
| hanwenzhu/LeanArchitect | 9 |
| kimihiro64/Robin1984 | 3 |
| lefttosolve2/open-math-agents | 1 |

`sources.json` gives the individual paths, hashes, direct imports, and upstream repositories and commits. The third-party source revisions include the Bombieri–Vinogradov proof at `7a1748306e026825ed6a5555516cc2f28989b2ac` and the Goldbach Lean project at `9d4c3a4010d42aedd9e7231bf94386019cfffccc`. The source of each BV-family module was matched to its recorded upstream git blob. The unchanged proof bodies and the original forms of the three Goldbach compatibility edits were matched to the expected upstream digests. Complete diffs for PrimeNumberTheoremAnd.Consequences, AnalyticNumberTheory.PrimeDistribution.ChebyshevTheta, MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiEinEulerTailAsymptotic appear in `patches/`. The `notices/` directory contains the license texts and upstream notices. Each source file retains its original credits. [Bombieri–Vinogradov](https://github.com/kimihiro64/bombieri-vinogradov/tree/7a1748306e026825ed6a5555516cc2f28989b2ac) · [Goldbach Lean](https://github.com/subfish-zhou/goldbach-lean/tree/9d4c3a4010d42aedd9e7231bf94386019cfffccc)
