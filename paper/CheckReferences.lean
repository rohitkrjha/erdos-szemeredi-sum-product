import IndependentResults
import CrossingProof.PanelCompression
import CrossingProof.NumericalHost
import FourPointCondition
import VerifiedNonTree

/- Read the manuscript index beside this file. Check the recorded module of
every name against the loaded environment, print the full type, and walk all
constants used by the indexed declarations. This file is a reader's check.
No proof file imports it. -/

open Lean Elab Command

set_option maxHeartbeats 0
set_option maxRecDepth 4000
set_option pp.proofs false

run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    if m.toString.startsWith "OAI" then throwError "unexpected import {m}"
  let folder := (System.FilePath.mk (← getFileName)).parent.getD "."
  let tab ← IO.FS.readFile (folder / "theorems.tsv")
  let mut cited : Std.HashSet Name := {}
  let mut todo : List Name := []
  let mut theorems := 0
  for row in (tab.splitOn "\n").drop 1 do
    if row.isEmpty then continue
    let [_, _, _, role, name, mod, _] := row.splitOn "\t"
      | throwError "malformed reference {row}"
    let n := name.toName
    let some ci := env.find? n | throwError "unknown declaration {name}"
    let some idx := env.getModuleIdxFor? n | throwError "missing owner for {name}"
    let actual := env.header.moduleNames[idx.toNat]!
    unless actual.toString == mod do throwError "{name} belongs to {actual}, expected {mod}"
    if role != "text" && !ci.isTheorem then throwError "theorem expected at {name}"
    if cited.contains n then continue
    cited := cited.insert n
    todo := n :: todo
    if ci.isTheorem then theorems := theorems + 1
    let kind := if ci.isTheorem then "theorem" else if ci.isDefinition then "definition" else "declaration"
    let ty ← liftTermElabM do Meta.ppExpr ci.type
    IO.println s!"{kind} {n}  [{actual}]\n{ty.pretty 104}\n"
  if cited.isEmpty then throwError "empty reference list"
  let mut seen : Std.HashSet Name := {}
  let mut found : NameSet := {}
  let kernel := env.toKernelEnv
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail
    if seen.contains n then continue
    seen := seen.insert n
    if n.toString.startsWith "OAI" then throwError "unexpected constant {n}"
    let some ci := kernel.find? n | throwError "missing constant {n}"
    if ci.isUnsafe || ci.isPartial then throwError "non-total dependency {n}"
    if ci matches .axiomInfo _ then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throwError "unexpected assumption {n}"
      found := found.insert n
    for m in ci.getUsedConstantsAsSet do
      if !seen.contains m then todo := m :: todo
  for a in [`propext, `Classical.choice, `Quot.sound] do
    unless found.contains a do throwError "expected {a} in the combined closure"
  IO.println "Assumptions across the cited declarations: propext, Classical.choice, Quot.sound"
  IO.println s!"PASS {cited.size} distinct declarations, including {theorems} theorems"
