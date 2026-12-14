import CrossingProof.WindowGlue

/- Chapter 8. §8.3. A terminal-free part cannot be isolated in a connected panel with at least one terminal. -/
set_option autoImplicit false
set_option maxHeartbeats 1240000
noncomputable section
open Classical
namespace SumProductProof.Window

open SumProductProof.Map Function
variable {b : ℕ} {I : Type} {k : I → ℕ} (W : ∀ i, Window b (k i))
  (φ : (Σ i, Fin (k i)) → Σ i, Fin (k i)) (inv : Involutive φ)

lemma exterior [NeZero b] (p : (glue W φ inv).Panel (terminals W)) (i : I)
    (empty : ∀ v, (W i).terminal v = none) : 0 < k i := by
  obtain ⟨⟨j,y⟩,m⟩ := (p.each 0).exists
  have ne : j ≠ i := by
    intro e
    subst j
    change (W i).terminal y = some 0 at m
    simp [empty] at m
  have g := (glue_preconn_iff W φ inv).mp p.preconn i j
  by_contra no
  apply ne
  have isolated (j) (h : WiringReach φ i j) : j = i := by
    induction h with
    | refl => rfl
    | tail _ e ih =>
      subst_vars
      obtain ⟨x,_⟩ := e
      exact (no (Nat.zero_lt_of_lt x.isLt)).elim
  exact isolated _ g

end SumProductProof.Window

end

