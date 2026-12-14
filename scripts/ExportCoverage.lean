import Lean

/- Enumerate the union of all referenced constants. Preserve the distinction
between numeric and textual components of each kernel name in the JSON output. -/
open Lean

def components (n : Name) : Json :=
  toJson (n.components.map fun p => match p with
    | .str _ s => toJson s
    | .num _ i => toJson i
    | .anonymous => Json.null)

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env := (← importModules #[{module := `IndependentResults}] {} 0).toKernelEnv
  let mut stack := [`IndependentResults.mixed, `IndependentResults.iterated,
    `IndependentResults.integers, `IndependentResults.erdos_szemeredi]
  let mut seen : Std.HashSet Name := {}
  while !stack.isEmpty do
    let n := stack.head!
    stack := stack.tail
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw <| IO.userError s!"Missing {n}"
    if ci.isUnsafe || ci.isPartial || n.toString.startsWith "OAI" then
      throw <| IO.userError s!"Forbidden dependency {n}"
    for ref in ci.getUsedConstantsAsSet do
      if !seen.contains ref then stack := ref :: stack
    IO.println (components n).compress
