import Lean

/- Compare the selected kernel types with those of a second clean compilation.
For transparent definitions also compare the bodies. Proof bodies may differ. -/
open Lean

def selections : List (String × List Name) :=
  [("CrossingStatement", [`SumProductProof.Crossing.Label, `SumProductProof.Crossing.Table,
      `SumProductProof.Crossing.Term, `SumProductProof.Crossing.Term.mk,
      `SumProductProof.Crossing.Term.contract, `SumProductProof.Crossing.Term.Small,
      `SumProductProof.CrossingRule]),
   ("MixedIterations", [`ErdosSzemeredi.Corollaries.SumProduct.sums,
      `ErdosSzemeredi.Corollaries.SumProduct.prods]),
   ("CrossingProof/NoCrossing", [`SumProductProof.no_crossing]),
   ("NoCrossingBridge", [`Ledger.nonTree_independent]),
   ("TraceComparison", [`Ledger.trace_transfer]),
   ("RealTestProof", [`Ledger.real_test_independent]),
   ("GeometricReduction", [`Ledger.Least.calibrated, `Ledger.NonTree.source]),
   ("IndependentSource", [`source_independent]),
   ("BoardDirectResults", [`DirectResults.sparse, `DirectResults.short_lists, `DirectResults.bounds]),
   ("IndependentResults", [`IndependentResults.bounds, `IndependentResults.mixed,
      `IndependentResults.iterated, `IndependentResults.integers, `IndependentResults.erdos_szemeredi]),
   ("CrossingProof/AssemblyProperties", [`SumProductProof.Kit.assembly]),
   ("CrossingProof/PanelCompression", [`SumProductProof.panel_compression]),
   ("CrossingProof/NumericalHost", [`SumProductProof.Scale.host_powers, `SumProductProof.Host.Fast.joint,
      `SumProductProof.Host.Fast.three]),
   ("VerifiedNonTree", [`Ledger.four_independent])]

def readData (root mod : String) : IO ModuleData := do
  let (data, _) ← readModuleData (System.FilePath.mk (root ++ "/" ++ mod ++ ".olean"))
  if data.isModule then throw <| IO.userError "Expected an ordinary project module"
  return data

def getDeclaration (data : ModuleData) (n : Name) : IO ConstantInfo := do
  let some ci := data.constants.find? (·.name == n)
    | throw <| IO.userError s!"Missing declaration {n}"
  return ci

def main (args : List String) : IO Unit := do
  let [first, second] := args | throw <| IO.userError "Expected two directories of compiled modules"
  if first == second then throw <| IO.userError "Expected two separate directories"
  let mut count := 0
  for (mod, names) in selections do
    let a ← readData first mod
    let b ← readData second mod
    for n in names do
      let x ← getDeclaration a n
      let y ← getDeclaration b n
      unless x.type == y.type && x.levelParams == y.levelParams && x.isTheorem == y.isTheorem do
        throw <| IO.userError s!"Types differ for {n}"
      unless x.value? == y.value? do throw <| IO.userError s!"Definition differs for {n}"
      IO.println s!"MATCH {n} definition={x.isDefinition}"
      count := count + 1
  IO.println s!"MATCHED {count} declarations"
