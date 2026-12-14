import BoardMarkedWords

/- Combine one local operation on a full power with a real-place
estimate. The marked letter may be any integer array admitting
the indicated integral correction. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace MarkedLift
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]
open Finset MarkedWords
variable {X B : Type} [Fintype X] [Fintype B] {L : Board Plane X}
    {z : Plane} {S : Finset Plane} {P U C : X → ℤ} {Z : X → ℚ}
    {m : ℕ} {c : ℚ} {h ζ δ b : ℝ}

omit [Fintype X] F in
lemma remainder (x : Space X m) (hd : 0 ≤ δ)
    (hu : ∀ x, |(U x:ℝ)| ≤ exp δ) :
    |((∏ j ∈ univ.erase x.1, U (x.2 j) : ℤ):ℝ)| ≤ exp (m*δ) := by
  rw [Int.cast_prod,abs_prod]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hu (x.2 j))).trans ?_
  rw [prod_const, ← Real.exp_nat_mul,Real.exp_le_exp]
  have h : (univ.erase x.1).card ≤ m :=
    (card_le_univ _).trans (Fintype.card_fin _).le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hd

omit [Fintype X] F in
lemma correction (hi : ∀ x, ∃ t : ℤ, c * (C x : ℚ) + Z x = t)
    (x : Space X m) :
    ∃ t : ℤ, (c • ((Int.cast : ℤ → ℚ) ∘ word U C m) + word ((Int.cast : ℤ → ℚ) ∘ U) Z m) x = (t:ℚ) := by
  obtain ⟨t,ht⟩ := hi (x.2 x.1)
  refine ⟨t * ∏ j ∈ univ.erase x.1, U (x.2 j),?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,word,Int.cast_mul,
    Int.cast_prod,← ht]
  ring

lemma marked_price (d : LocalChoice L z (Int.cast ∘ P) (Int.cast ∘ U) Z B)
    (hp : charges.qval L (Int.cast ∘ P) ≤ ↑b) :
    charges.qval (marked z L m) (word (Int.cast ∘ U) Z m) ≤ ↑(m*b) := by
  refine (charges.qcontract (select d m)).trans ?_
  rw [charges.qpow,← nsmul_eq_mul,WithBot.coe_nsmul]
  exact nsmul_le_nsmul_right hp m

lemma bound (d : LocalChoice L z (Int.cast ∘ P) (Int.cast ∘ U) Z B)
    (hs : z ∈ S) (hl : L.supp ⊆ S)
    (hp : charges.qval L (Int.cast ∘ P) ≤ ↑b)
    (hi : ∀ x, ∃ t : ℤ, c * (C x : ℚ) + Z x = t) (hc : c ≠ 0)
    (hd : 0 ≤ δ) (hz : 0 < ζ) (hh : 8 ≤ ζ*h)
    (hm : (m:ℝ)*δ ≤ ζ*h/4)
    (hw : (Fintype.card (Space X m):ℝ) ≤ exp (ζ*h/4))
    (hu : ∀ x, |(U x:ℝ)| ≤ exp δ)
    (he : ∀ x, |(c:ℝ)*(C x:ℝ)| ≤ exp (-(3*ζ*h/4)))
    (hv : ∀ x, |(Z x:ℝ)| ≤ exp ((ζ+2)*h)) :
    charges.qval (marked z L m) (Int.cast ∘ word U C m) ≤ ↑(m*b+charges.extra S ζ) := by
  rw [← charges.qscale _ hc]
  refine Tested.real_lift ready.test ⟨_,hs⟩ (MarkedWords.support hs hl) hz hh hw
    (correction hi) ?_ ?_ (marked_price d hp)
  · intro i
    simp only [Pi.smul_apply,Function.comp_apply,word,smul_eq_mul,Rat.cast_mul,
      Rat.cast_intCast,Int.cast_mul,← mul_assoc,abs_mul _ (((∏ j ∈ univ.erase i.1, U (i.2 j):ℤ):ℝ))]
    refine (mul_le_mul (he _) (remainder i hd hu) (abs_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [hm]
  · intro i
    have hpos := pos_of_mul_pos_right (by linarith : 0 < ζ*h) hz.le
    have hr := remainder i hd hu
    rw [Int.cast_prod] at hr
    simp only [word,Rat.cast_mul,Rat.cast_prod,Function.comp_apply,Rat.cast_intCast,abs_mul]
    refine (mul_le_mul (hv _) hr (abs_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [hpos,hm,hh]

end
end MarkedLift
