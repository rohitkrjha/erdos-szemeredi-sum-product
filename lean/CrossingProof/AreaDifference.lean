import CrossingProof.PointEdges

/- Chapter 8. §8.3. A difference of linear area formulas annihilating circulations is a vertex coboundary, with a specified value at every marked terminal. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Euler.Net

open Function Module
variable {V : Type} {b : ℕ} (N : Net V b)

variable [Fintype V]

def discrepancy (a : Dart V → ℚ) (w : Fin b → ℚ) : N.edges →ₗ[ℚ] ℚ where
  toFun x := dot a x.val - dot w (x.val ∘ N.t)
  map_add' u v := by
    change dot a (u.val+v.val) - dot w (u.val ∘ N.t + v.val ∘ N.t) = _
    rw [map_add,map_add]
    abel
  map_smul' r u := by
    change dot a (r • u.val) - dot w (r • (u.val ∘ N.t)) = r • _
    rw [map_smul,map_smul,smul_sub]

lemma out_diff (a : Dart V → ℚ) (w : Fin b → ℚ) (i) :
    N.discrepancy a w (N.out i) = a (N.t i)-w i := by
  have restrict : delta (N.t i) ∘ N.t = delta i := by
    funext j
    simp [delta,N.inj.eq_iff]
  change dot a (delta (N.t i)) - dot w (delta (N.t i) ∘ N.t) = _
  rw [restrict,dot_delta,dot_delta]

lemma along_diff (a : Dart V → ℚ) (w : Fin b → ℚ) (d) :
    N.discrepancy a w (N.along d) = a d-a (N.g.flip d) := by
  have restrict : (N.along d).val ∘ N.t = 0 := funext (N.along_terminal d)
  change dot a (delta d - delta (N.g.flip d)) - dot w ((N.along d).val ∘ N.t) = _
  rw [restrict,map_zero,sub_zero,map_sub,dot_delta,dot_delta]

lemma potentials (a : Dart V → ℚ) (w : Fin b → ℚ)
    (vanish : ∀ x : N.edges, N.balance x = 0 → N.discrepancy a w x = 0) :
    ∃ u : V → ℚ, (∀ i, a (N.t i) - w i = u (N.t i).1) ∧
      ∀ d, a d - a (N.g.flip d) = u d.1 - u (N.g.flip d).1 := by
  obtain ⟨g,hg⟩ := through N.balance _ vanish
  refine ⟨fun v => g (delta v),fun i => ?_,fun d => ?_⟩
  · rw [← N.out_diff, hg,N.out_total]
  rw [← N.along_diff,hg,N.along_total,map_sub]

end SumProductProof.Map.Euler.Net

end

