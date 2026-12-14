import IntegerSeries

/- Local sums of differently ordered copies of a single tensor use just
one set of indices. Joining unrelated series instead charges their number
to the count of terms. -/
set_option autoImplicit false
set_option maxHeartbeats 815000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y I : Type} [Finite X] [Finite Y] {H : Book S} {B : Board S X} {C : Board S Y}
  {x : X → ℤ} {y : Y → ℤ} {p : ℕ} {a b u v ρ : ℝ} {D : Finset S}

lemma Budget.overlay (h : Budget H p ρ B x a u) (hD : D.Nonempty) (hs : C.supp ⊆ D)
    (A : Finset I) (f : I → Y → X) (hf : ∀ i ∈ A, C.Local B (f i))
    (e : ∀ z, y z = ∑ i ∈ A, x (f i z)) (hc : log A.card ≤ b) :
    Budget H p ρ C y (a + H.width D * b) u := by
  obtain ⟨s,rfl,hsz,hcost⟩ := h
  let d : Series Y := ⟨s.J, s.index, fun j => ∑ i ∈ A, s.term j ∘ f i⟩
  refine ⟨d,?_,hsz,fun j => ?_⟩
  · funext z
    rw [e]
    simp only [Series.apply,d,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
  dsimp only [d]
  rw [add_right_comm a]
  exact H.sum hD hs (fun i hi =>
    (H.val_le_of_pull (hf i hi) (fun _ => rfl)).trans (hcost j)) hc


lemma Budget.merge [Fintype I] {z : I → X → ℤ}
    (h : ∀ i, Budget H p ρ B (z i) a u) (hc : (Fintype.card I:ℝ) ≤ exp v) :
    Budget H p ρ B (∑ i, z i) a (u+v) := by
  choose s hs hsz hcost using h
  let d : Series X := ⟨Σ i, (s i).J,fun j => (s j.1).index j.2, fun j => (s j.1).term j.2⟩
  refine ⟨d,?_,?_,fun j => hcost j.1 j.2⟩
  · simp only [hs,d,Series.apply,Fintype.sum_sigma]
  simp only [d,Fintype.card_sigma,Nat.cast_sum,Real.exp_add]
  have hj := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hsz i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,mul_comm] at hj
  exact hj.trans (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le)


end
end Ledger
