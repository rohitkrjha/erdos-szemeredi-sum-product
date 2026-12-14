import Lean
import Lean.Replay

/- Replay in dependency order. Only Mathlib is imported into the starting
environment. Each local file is read as data and its declarations are sent to
the kernel before any later file can refer to them. -/
open Lean

def conclusions : List Name :=
  [`SumProductProof.no_crossing, `Ledger.nonTree_independent, `source_independent,
   `IndependentResults.mixed, `IndependentResults.iterated,
   `IndependentResults.integers, `IndependentResults.erdos_szemeredi,
   `SumProductProof.panel_compression, `SumProductProof.Host.Fast.joint,
   `Ledger.four_independent]

def replayOne (env : Kernel.Environment) (seen : Std.HashSet Name) (src : String) :
    IO (Kernel.Environment × Nat × Nat) := do
  let path := System.FilePath.mk (".lake/build/lib/lean/" ++ src.replace "." "/" ++ ".olean")
  let (data, _) ← readModuleData path
  if data.isModule then throw <| IO.userError s!"Unsupported split module {src}"
  for imp in data.imports do
    unless seen.contains imp.module do
      throw <| IO.userError s!"{src} imports unmet dependency {imp.module}"
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut repeated := 0
  for ci in data.constants do
    if ci matches .axiomInfo _ then
      throw <| IO.userError s!"Unexpected assumption {ci.name} in {src}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Non-total declaration {ci.name} in {src}"
    if ci.name.toString.startsWith "OAI" || decls.contains ci.name then
      throw <| IO.userError s!"Invalid declaration {ci.name} in {src}"
    if let some earlier := env.find? ci.name then
      repeated := repeated + 1
      let .thmInfo a := earlier | throw <| IO.userError s!"Repeated non-theorem {ci.name}"
      let .thmInfo b := ci | throw <| IO.userError s!"Repeated non-theorem {ci.name}"
      unless a.type == b.type && a.levelParams == b.levelParams && a.all == b.all do
        throw <| IO.userError s!"Inconsistent theorem {ci.name}"
      -- The standard replay accepts repeats of the same statement. Check each
      -- additional proof under a fresh name in a temporary environment too.
      let key := Name.str `ReplayDuplicate ci.name.toString
      if (env.find? key).isSome then throw <| IO.userError s!"Name collision {key}"
      let duplicate : ConstantInfo := .thmInfo { b with name := key, all := [key] }
      let checked ← env.replay (({} : Std.HashMap Name ConstantInfo).insert key duplicate)
      unless (checked.find? key).isSome do throw <| IO.userError s!"Repeat failed for {ci.name}"
      IO.println s!"RECHECKED {src} {ci.name} sameProof={a.value == b.value}"
    decls := decls.insert ci.name ci
  let next ← env.replay decls
  for ci in data.constants do
    unless (next.find? ci.name).isSome do
      throw <| IO.userError s!"Missing declaration {ci.name} after replay"
  return (next, decls.size, repeated)

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Mathlib}] {} 0
  let mut seen := Std.HashSet.ofArray base.header.moduleNames
  for n in base.header.moduleNames do
    if n.toString.startsWith "OAI" then throw <| IO.userError s!"Forbidden base module {n}"
  IO.println s!"BASE {seen.size} modules"
  let mut env := base.toKernelEnv
  for n in conclusions do
    if (env.find? n).isSome then throw <| IO.userError s!"Unexpected preloaded target {n}"
  let mut total := 0
  let mut overlap := 0
  for src in args do
    let m := src.toName
    if m.isAnonymous || seen.contains m || src.startsWith "OAI" ||
        src.contains '/' || src.contains '\\' then
      throw <| IO.userError s!"Invalid module {src}"
    let (next, count, repeated) ← replayOne env seen src
    seen := seen.insert m
    env := next
    total := total + count
    overlap := overlap + repeated
    IO.println s!"CHECKED {src} {count} {repeated}"
    (← IO.getStdout).flush
  for n in conclusions do
    let some ci := env.find? n | throw <| IO.userError s!"Missing conclusion {n}"
    unless ci.isTheorem do throw <| IO.userError s!"Expected theorem {n}"
    IO.println s!"THEOREM {n}"
  IO.println s!"FILES {args.length} DECLARATIONS {total} REPEATED {overlap}"
  IO.println "REPLAY PASS"
