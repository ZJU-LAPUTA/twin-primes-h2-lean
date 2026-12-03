import Lean.Environment

/-- Print the direct imports recorded by Lean in each compiled module. -/
def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "Expected a tab-separated module/path table")
  let lines := (← IO.FS.readFile input).splitOn "\n"
  for row in lines do
    if !row.isEmpty then
      let [name, path] := row.splitOn "\t" | throw (IO.userError "Invalid row")
      let (data, _) ← Lean.readModuleData path
      IO.println (String.intercalate "\t" (name :: (data.imports.toList.map (·.module.toString))))
