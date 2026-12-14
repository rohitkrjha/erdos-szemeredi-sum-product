import ManyMovements
import PreservedMidpoint

/- At zero penalty the auxiliary comparison coincides with the original value. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)


open Filter
variable {S X : Type} [Finite X] {H : Book S} {B : Board S X}
    {v : X → ℤ} {a c : ℝ} {p : ℕ} {D : Finset S} {F : S → S → Prop}

lemma Budget.no_rate (h : Budget H p 0 B v a c) (hd : D.Nonempty) (hs : B.supp ⊆ D) :
    H.val B v ≤ ↑(a + H.width D * c) := by
  obtain ⟨w,rfl,hc,hw⟩ := h
  by_cases ht : Fintype.card w.J = 0
  · let := Fintype.card_eq_zero_iff.mp ht
    simp [Series.apply]
  apply H.sum hd hs
  · intro i _
    by_cases z : (p:ℤ)^w.index i = 0
    · simp [z]
    rw [H.scale _ _ z]
    simpa [rate] using hw i
  rw [Finset.card_univ]
  exact (Real.log_le_iff_le_exp (by positivity)).mpr hc

lemma Plain.no_rate (h : Plain H p 0 B v a) (hd : D.Nonempty) (hs : B.supp ⊆ D) :
    H.val B v ≤ ↑a := by
  by_cases z : v = 0
  · simp [z]
  rw [H.val_eq_real B z,WithBot.coe_le_coe]
  by_contra! t
  have l : 0 < 1 + H.width D := by linarith only [H.positive D]
  let ε := (H.real B v - a)/(1+H.width D)
  have he : 0 < ε := div_pos (sub_pos.mpr t) l
  obtain ⟨n,hn,k⟩ := ((eventually_gt_atTop (0:ℕ)).and (h _ (half_pos he))).exists
  have w := k.no_rate hd ((B.supp_pow _).trans hs)
  rw [H.power,H.val_eq_real B z,← WithBot.coe_nsmul,nsmul_eq_mul,WithBot.coe_le_coe] at w
  have u : ε*(1+H.width D) = H.real B v - a := div_mul_cancel₀ _ l.ne'
  linarith only [w,congrArg (fun x : ℝ => (n:ℝ)*x) u,
    mul_pos (show 0 < (n:ℝ) from by exact_mod_cast hn) (sub_pos.mpr t)]

lemma Ride.no_rate (h : Ride H p 0 F B v a)
    (hd : D.Nonempty) (hs : B.supp ⊆ D) (hr : Inside D F) : H.val B v ≤ ↑a := by
  induction h with
  | plain h => exact h.no_rate hd hs
  | @drop X _ B v a s t e J _ _ _ ih =>
    have l := ih (hr.extra hs e J)
    by_cases z : v = 0
    · simp [z]
    rw [H.pair,H.val_eq_real _ z,H.val_eq_real _ (wire_live _),
      ← WithBot.coe_add,WithBot.coe_le_coe] at l
    rw [H.val_eq_real _ z,WithBot.coe_le_coe]
    exact le_of_add_le_add_right l

lemma Tight.no_rate (h : Tight H p 0 (withinSet D) B v a)
    (hd : D.Nonempty) (hs : B.supp ⊆ D) : H.val B v ≤ ↑a := by
  by_cases z : v = 0
  · simp [z]
  rw [H.val_eq_real B z,WithBot.coe_le_coe]
  apply le_of_forall_pos_le_add
  intro ε he
  have t := (h ε he).no_rate hd hs (withinSet.inside D)
  rwa [H.val_eq_real B z,WithBot.coe_le_coe] at t

end
end Ledger
