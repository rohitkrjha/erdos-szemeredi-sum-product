import Lean
import Lean.Replay

/- Walk the imported environment and the proof terms themselves. The checks below
use Lean's ordinary module loader. This file is outside the proof library. -/
open Lean

def requested : List Name :=
  [`IndependentResults.mixed, `IndependentResults.iterated,
   `IndependentResults.integers, `IndependentResults.erdos_szemeredi]

def milestones : List Name :=
  [`source_independent, `Ledger.real_test_independent, `Ledger.trace_transfer,
   `Ledger.Least.calibrated, `Ledger.NonTree.source, `Ledger.nonTree_independent,
   `SumProductProof.no_crossing, `DirectResults.short_lists, `DirectResults.sparse,
   `DirectResults.bounds, `IndependentResults.bounds]

def proofWalk (env : Kernel.Environment) (root : Name) : IO Unit := do
  let mut seen : Std.HashSet Name := {}
  let mut todo := [root]
  let mut foundations : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail
    if seen.contains n then continue
    seen := seen.insert n
    if n.toString.startsWith "OAI" then
      throw <| IO.userError s!"Forbidden dependency {n}"
    let some info := env.find? n | throw <| IO.userError s!"Unresolved name {n}"
    if info.isUnsafe || info.isPartial then
      throw <| IO.userError s!"Non-total declaration in proof {n}"
    if info matches .axiomInfo _ then
      foundations := foundations.insert n
      unless [`propext,`Classical.choice,`Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected assumption {n}"
    for ref in info.getUsedConstantsAsSet do
      if !seen.contains ref then todo := ref :: todo
  for n in milestones do
    unless seen.contains n do
      throw <| IO.userError s!"{root} lacks expected proof step {n}"
  IO.println s!"PROOF {root} visited {seen.size} constants"
  for n in milestones do IO.println s!"USES {root} {n}"
  for n in foundations do IO.println s!"ASSUMPTION {root} {n}"

def supplements : List Name :=
  [`SumProductProof.Kit.assembly, `SumProductProof.panel_compression,
   `SumProductProof.Scale.host_powers, `SumProductProof.Host.Fast.joint,
   `SumProductProof.Host.Fast.three, `Ledger.four_independent]

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let extra := args.contains "--supplements"
  let primary : Array Import := #[{module := `IndependentResults}]
  let additional : Array Import :=
    #[{module := `CrossingProof.PanelCompression}, {module := `CrossingProof.NumericalHost},
      {module := `VerifiedNonTree}, {module := `FourPointCondition}]
  let env ← importModules (if extra then primary ++ additional else primary) {} 0
  for n in env.header.moduleNames do
    if n.toString.startsWith "OAI" then
      throw <| IO.userError s!"Forbidden module {n}"
    IO.println s!"MODULE {n}"
  IO.println s!"TOTAL {env.header.moduleNames.size} imported modules"
  let targets := if extra then supplements else requested
  for n in targets do
    let some k := env.toKernelEnv.find? n | throw <| IO.userError s!"Missing result {n}"
    unless k.isTheorem do throw <| IO.userError s!"Expected theorem {n}"
    if !extra then proofWalk env.toKernelEnv n
  (← IO.getStdout).flush
  if args.contains "--replay" then
    let base ← importModules (if extra then primary else #[{module := `Mathlib}]) {} 0
    let skip := Std.HashSet.ofArray base.header.moduleNames
    let mut addition : Std.HashMap Name ConstantInfo := {}
    let mut count := 0
    for mod in env.header.moduleNames, data in env.header.moduleData do
      if skip.contains mod then continue
      IO.println s!"LOCAL {mod}"
      count := count + 1
      for ci in data.constants do
        if ci matches .axiomInfo _ then
          throw <| IO.userError s!"Extra assumption {ci.name} in {mod}"
        if ci.isUnsafe || ci.isPartial then
          throw <| IO.userError s!"Non-total declaration {ci.name} in {mod}"
        addition := addition.insert ci.name ci
    IO.println s!"REPLAY Input contains {count} modules with {addition.size} distinct constants outside the base"
    (← IO.getStdout).flush
    let checked ← base.toKernelEnv.replay addition
    for n in targets do
      unless (checked.find? n).isSome do throw <| IO.userError s!"Missing replay result {n}"
    IO.println "REPLAY PASS"
  IO.println "DEPENDENCIES PASS"
