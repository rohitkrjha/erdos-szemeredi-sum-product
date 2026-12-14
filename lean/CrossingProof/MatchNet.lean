import CrossingProof.VisibleList

/- Chapter 8. §8.7. Check both directions. Testing only the displayed packets would miss a coordinate omitted from the proposed vector. -/
set_option autoImplicit false
set_option maxHeartbeats 1770000
noncomputable section
open Classical
namespace SumProductProof.Second

open Soup Codec
variable {s : Scale}

variable [s.Ample] {σ C I J : Type} [Fintype I] [Fintype J] {D : Signals σ}
  {c : Codec C} {d : σ → I → C} {a : σ → I → ℤ} {e : σ → J → C} {b : σ → J → ℤ}

lemma Visible.compare (u : Visible s c D d a) (v : Visible s c D e b)
    (l : c.len ≤ shortWidth s) :
    Test (smallArity s) D (s.B (10^18)) (fun t => net (d t) (a t) = net (e t) (b t)) := by
  have readout {x : σ → C} (p : c.Easy (smallArity s) D (readCost s) x) :=
    (u.access l p).eq (v.access l p) (wide s) (fun _ => u.bound _ _) (fun _ => v.bound _ _)
  have r := (Test.all (fun i => readout (u.dst i))).and (Test.all (fun i => readout (v.dst i)))
  refine (r.congr (fun _ => (compare_net ..).symm)).mono ?_
  have j := v.number
  have i := u.number
  unfold listCap at j i
  unfold wide
  polycost s

end SumProductProof.Second

end

