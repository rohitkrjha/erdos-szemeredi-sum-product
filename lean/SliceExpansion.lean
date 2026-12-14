import PricedSlice
import ContractedGrade

/- Chapter 7. Contract a whole slice, restoring the common denominator only after the price of each integral output has been estimated. -/
set_option autoImplicit false
set_option maxHeartbeats 1860000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable [Fintype X] [Fintype Y] {f : X → ℤ} {u : X × Y → ℝ}

omit [Fintype Y] in
lemma Slice.equal (L : Slice g C w n P f) (u : X × Y → ℝ) (y : Y) :
    act f u y = ∑ j, (L.den:ℝ)⁻¹ * act (L.term j) u y := by
  have v : (L.den:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast L.pos)
  have e (x : X) : (L.den:ℝ) * (f x:ℝ) = ∑ j, (L.term j x:ℝ) := by
    have h := congrArg (fun z : X → ℤ => (z x:ℝ)) L.total
    simpa only [Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast,
      Finset.sum_apply,Int.cast_sum] using h
  rw [← Finset.mul_sum,← inv_mul_cancel_left₀ v (act f u y)]
  congr 1
  simp only [act,Finset.mul_sum,← mul_assoc,e,Finset.sum_mul]
  rw [Finset.sum_comm]

def Slice.Est (L : Slice g C w n P f) (u : X × Y → ℝ) (a : ℝ) :=
  ∀ j y, |act (L.term j) u y| ≤
    (Fintype.card Y:ℝ) * exp (log L.den + a + g.γ*L.grade j)

lemma Slice.expand (L : Slice g C w n P f) (hn : 0 < n)
    (e : Kernels (P.prod (Q.map i)) u k) (hk : (k:ℝ) ≤ exp r)
    (hj : Terms L.J r) (h : L.Est u a) :
    ∃ H, Rated H C (tax g) ∧ ∃ b, Spectrum H n Q (act f u) g.γ b r a := by
  let v (j : L.J) (y : Y) := (L.den:ℝ)⁻¹ * act (L.term j) u y
  obtain ⟨H,p,b,t⟩ := gather (fun j H b => Span H n (L.grade j) Q (v j) b r)
    (fun j => (L.price j).expand hn e hk (L.den:ℝ)⁻¹)
    (fun _ _ _ _ _ w h k => w.enlarge h k le_rfl)
  refine ⟨H,p,b,L.J,inferInstance,L.grade,v,hj,t,fun j y => ?_,L.equal u⟩
  have k : 0 < (L.den:ℝ) := by exact_mod_cast L.pos
  dsimp only [v]
  rw [Nat.card_eq_fintype_card,abs_mul,abs_inv,abs_of_pos k,inv_mul_le_iff₀ k]
  refine (h j y).trans (le_of_eq ?_)
  rw [add_assoc,Real.exp_add (log _),Real.exp_log k]
  ring

end Ledger.Lift

end

