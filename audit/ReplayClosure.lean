import Lean.CoreM
import Lean.Replay

open Lean

/-- Replay the full constant closure of the final mathematical theorems into the official baseline,
using the same kernel replay operation as Lean's shipped leanchecker. -/
unsafe def main (args : List String) : IO Unit := do
  let [baseFile, selectionFile] := args | throw (IO.userError "Expected baseline and module/declaration lists")
  initSearchPath (← findSysroot)
  let baseline := ((← IO.FS.readFile baseFile).splitOn "\n").filter (!·.isEmpty)
  let mut selection : Std.HashMap String String := {}
  let mut modules : Std.HashSet String := {}
  for line in (← IO.FS.readFile selectionFile).splitOn "\n" do
    if !line.isEmpty then
      let [mod, decl] := line.splitOn "\t" | throw (IO.userError "Invalid closure row")
      if selection.contains decl then throw (IO.userError s!"Duplicate requested declaration {decl}")
      selection := selection.insert decl mod
      modules := modules.insert mod
  let imps : Array Import := (baseline.map (fun name => { module := name.toName })).toArray
  Lean.withImportModules imps {} fun env => do
    let mut newConstants : Std.HashMap Name ConstantInfo := {}
    let mut partsHeld : Array CompactedRegion := #[]
    let mut safeCount := 0
    if (env.toKernelEnv.find? `OMA.solution).isSome || (env.toKernelEnv.find? `H2ExactStatementAudit).isSome then
      throw (IO.userError "Baseline already contains a target theorem")
    for m in modules do
      let obj ← findOLean m.toName
      let mut parts := #[obj]
      let serverFile := OLeanLevel.server.adjustFileName obj
      if ← serverFile.pathExists then
        parts := parts.push serverFile
        let privateFile := OLeanLevel.private.adjustFileName obj
        if ← privateFile.pathExists then
          parts := parts.push privateFile
      let data ← readModuleDataParts parts
      partsHeld := partsHeld ++ data.map (·.2)
      let some full := data.back? | throw (IO.userError s!"Missing module {m}")
      for n in full.1.constNames, ci in full.1.constants do
        if selection.get? n.toString == some m then
          if (env.toKernelEnv.find? n).isSome || newConstants.contains n then
            throw (IO.userError s!"Selected declaration would replace an existing declaration: {m} {n}")
          if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unsupported declaration {n}")
          if let .axiomInfo _ := ci then throw (IO.userError s!"New axiom {n}")
          newConstants := newConstants.insert n ci
          safeCount := safeCount+1
    unless safeCount == selection.size do throw (IO.userError s!"Matched {safeCount} of {selection.size} requested declarations")
    IO.println s!"Official baseline imported; replaying all {safeCount} selected declarations from {modules.size} modules. No new axioms, unsafe or partial declarations."
    (← IO.getStdout).flush
    let checked ← env.replay newConstants
    let kernel := checked.toKernelEnv
    for name in [`OMA.solution, `H2ExactStatementAudit] do
      let some (.thmInfo info) := kernel.find? name | throw (IO.userError s!"Final kernel theorem missing: {name}")
      let some (.thmInfo expected) := newConstants[name]? | throw (IO.userError s!"Input is not a theorem: {name}")
      unless info.type == expected.type do throw (IO.userError s!"Changed theorem type: {name}")
    IO.println s!"Kernel replay passed with both final theorems present; {partsHeld.size} mapped object parts."
