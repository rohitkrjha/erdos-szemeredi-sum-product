import CrossingProof.Descent
import CrossingProof.PlaceGraph

/- Chapter 8. §8.2. With b the floor of w divided by twice the squared polygon size, bound the depth independently of w. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch.Polygon

open Filter

lemma straighten (cross : CrossingRule) (N C A : ℕ) (hn : 0 < N) :
    ∀ᶠ w in atTop, ∀ s, 0 < s → s ≤ N → ∀ P : Polygon N w s,
      P.Small C → P.Approx (A*w) (w/4) := by
  let J := 2*(N*N)
  let cap := N*N*(4*(N*N))
  have hj : 0 < J := by unfold J; positivity
  have big : N*N ≤ J := by unfold J; omega
  filter_upwards [descent cross N J hj big (cap*J+1) C A 4 (by decide),
    eventually_ge_atTop J] with w h hw
  intro s hs sn P a
  apply h s hs sn P a
  calc
    P.energy ≤ N*N*(4*w*(N*N)) := energy_le _ a.load
    _ = cap*w := by unfold cap; ring
    _ ≤ cap*(2*J*(w/J)) := Nat.mul_le_mul_left _ (div_lower _ _ hj hw)
    _ = cap*J*(2*(w/J)) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _)
      (Nat.mul_pos (by decide) (Nat.div_pos hw hj))

variable {N w s : ℕ}

lemma Approx.count {P : Polygon N w s} {m a b : ℕ} (h : P.Approx m a) (e : a ≤ b) :
    P.Approx m b := by
  obtain ⟨I,i,t,hc,ht,he⟩ := h
  exact ⟨I,i,t,hc.trans (Nat.pow_le_pow_right (by decide) e),ht,he⟩

end SumProductProof.Patch.Polygon

end

