import Lean

open Lean Lean.Elab.Command

namespace DeclClosure

private def allowedModules (env : Environment) (entry : Name) : CommandElabM NameSet := do
  let mut seen : NameSet := {}
  let mut pending := #[entry, `Mathlib]
  while let some moduleName := pending.back? do
    pending := pending.pop
    unless seen.contains moduleName do
      let some index := env.getModuleIdx? moduleName
        | throwError "Missing base module {moduleName}"
      seen := seen.insert moduleName
      pending := pending ++ env.header.moduleData[index.toNat]!.imports.map (·.module)
  return seen

private def usedIn (e : Expr) : IO NameSet := do
  let names ← IO.mkRef ({} : NameSet)
  e.forEach fun subterm => do
    match subterm with
    | .const n _ | .proj n _ _ => names.modify (·.insert n)
    | _ => pure ()
  names.get

private def dependencies (decl : ConstantInfo) (signature : NameSet) : IO NameSet := do
  let mut deps := signature
  if let some e := decl.value? (allowOpaque := true) then
    deps := deps ++ (← usedIn e)
  match decl with
  | .inductInfo v => deps := deps ++ .ofList (v.all ++ v.ctors)
  | .ctorInfo v => deps := deps.insert v.induct
  | .recInfo v =>
    deps := deps ++ .ofList v.all
    for rule in v.rules do
      deps := (deps.insert rule.ctor) ++ (← usedIn rule.rhs)
  | _ => pure ()
  return deps

private def kind (info : ConstantInfo) : String :=
  match info with
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def getRange (name : Name) : CommandElabM (Option (Name × DeclarationRanges)) := do
  let mut n := name
  while !n.isAnonymous do
    if let some r ← findDeclarationRanges? n then return some (n, r)
    if let some user := privateToUserName? n then
      if let some r ← findDeclarationRanges? user then return some (user,r)
    n := n.getPrefix
  return none

private def rangeJson (r : DeclarationRange) : Json :=
  Json.mkObj [("start", toJson #[r.pos.line,r.pos.column]),
    ("end", toJson #[r.endPos.line,r.endPos.column])]

private def moduleOf (env : Environment) (n : Name) : CommandElabM Name := do
  let some i := env.getModuleIdxFor? n | throwError "Unknown module for {n}"
  return env.header.modules[i.toNat]!.module

def write (official target : Name) (file : System.FilePath) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let allowed ← allowedModules env official
  let mut seen : NameSet := {}
  let mut usedModules : NameSet := {}
  let mut work := #[target]
  let mut rows := #[]
  let mut baseRefs : NameSet := {}
  while let some n := work.back? do
    work := work.pop
    unless seen.contains n do
      seen := seen.insert n
      let owner ← moduleOf env n
      if allowed.contains owner then
        baseRefs := baseRefs.insert n
      else
        usedModules := usedModules.insert owner
        let some info := env.checked.get.find? n
          | throwError "Missing imported body for {n} in {owner}"
        let mut here := #[]
        let mut types := #[]
        let signature ← usedIn info.type
        for dep in (← dependencies info signature).toArray.qsort Name.lt do
          let moduleName ← moduleOf env dep
          if allowed.contains moduleName then
            baseRefs := baseRefs.insert dep
          else
            here := here.push dep
            if signature.contains dep then types := types.push dep
            unless seen.contains dep do work := work.push dep
        let location ← getRange n
        let sourceModule ← match location with
          | some (rangeOwner, _) => do
            let some index := env.getModuleIdxFor? rangeOwner | pure none
            pure (some env.header.modules[index.toNat]!.module)
          | none => pure none
        if let some source := sourceModule then
          unless allowed.contains source do usedModules := usedModules.insert source
        rows := rows.push (Json.mkObj [
          ("name",toJson n.toString), ("userName",toJson (privateToUserName n).toString),
          ("module",toJson owner.toString), ("kind",toJson (kind info)),
          ("range",toJson (location.map (fun r => rangeJson r.2.range))),
          ("selection",toJson (location.map (fun r => rangeJson r.2.selectionRange))),
          ("rangeOwner",toJson (location.map (fun r => r.1.toString))),
          ("rangeModule",toJson (sourceModule.map Name.toString)),
          ("rangeOnBase",toJson (sourceModule.any allowed.contains)),
          ("typeDependencies",toJson (types.map Name.toString)),
          ("dependencies",toJson (here.map Name.toString))])
        if rows.size % 1000 == 0 then IO.println s!"Explored {rows.size} local declarations"
  let mut modules := #[]
  for h : idx in [:env.header.modules.size] do
    let moduleName := env.header.modules[idx].module
    if usedModules.contains moduleName then
      modules := modules.push (Json.mkObj [("name",toJson moduleName.toString),
        ("imports",toJson (env.header.moduleData[idx]!.imports.map (·.module.toString)))])
  let result := Json.mkObj [("target", toJson target.toString), ("official", toJson official.toString),
    ("modules",Json.arr modules), ("declarations",Json.arr rows),
    ("baseReferences",toJson (baseRefs.toArray.qsort Name.lt |>.map Name.toString))]
  IO.FS.writeFile file result.compress
  logInfo m!"{target}: {modules.size} local modules, {rows.size} local declarations, {baseRefs.size} verified-environment references"

end DeclClosure
