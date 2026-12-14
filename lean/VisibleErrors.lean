import SeriesRules

/- On a format of dimension at most p^e, every integral error divisible
by p is affordable at the chosen weight. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X : Type} [Finite X] {H : Book S} {D : Finset S}
    {B : Board S X} {t : X → ℤ} {W : ℝ} {p e : ℕ}

lemma Book.pure_free (H : Book S) (h : B.Pure t) (s : S) : H.val B t ≤ 0 := by
  let A := Board.atom s Unit
  have hr := Board.res_pull_mul (1 : Unit → ℤ) (B:=A)
    (f:=fun _ => ()) (fun _ _ _ _ _ => rfl) h
  have hi := H.contract hr
  rw [H.single] at hi
  simpa only [Pi.one_apply,one_mul] using hi

lemma Book.card (H : Book S) (hD : D.Nonempty) (hs : B.supp ⊆ D) (x : X → ℤ) :
    H.val B x ≤ ↑(H.width D * log (Nat.card X)) := by
  let _ := Fintype.ofFinite X
  obtain ⟨s,hs'⟩ := hD
  let u : X → X → ℤ := fun i z => x i * (if z = i then 1 else 0)
  have hh (i : X) : B.Pure (u i) :=
    (B.pure_const _).mul (Board.Pure.one B)
  have eq : x = ∑ i, u i := by ext; simp [u,mul_ite]
  have h := H.total ⟨s,hs'⟩ hs Finset.univ u (b:=0)
    (fun i _ => by rw [WithBot.coe_zero];exact H.pure_free (hh i) s)
  rw [← eq,zero_add,Finset.card_univ,← Nat.card_eq_fintype_card] at h
  exact h

def temp (W : ℝ) (e : ℕ) := max (W*e) 1

lemma temp_pos (W : ℝ) (e : ℕ) : 0 < temp W e := zero_lt_one.trans_le (le_max_right _ _)

lemma Plain.divisible (p : ℕ)
    (hs : D.Nonempty) (hl : B.supp ⊆ D) (hw : H.width D ≤ W)
    (hn : Nat.card X ≤ p^e) (y : X → ℤ) :
    Plain H p (temp W e) B ((p:ℤ) • y) 0 := by
  rw [← pow_one (p:ℤ)]
  apply Plain.shift
  refine (H.card hs hl y).trans (WithBot.coe_le_coe.mpr ?_)
  have h1 : log (Nat.card X) ≤ e * log p := by
    by_cases h : Nat.card X = 0
    · rw [h,Nat.cast_zero,Real.log_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
    have hm := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))
      (Nat.cast_le.mpr hn : (Nat.card X:ℝ) ≤ (p^e:ℕ))
    rwa [Nat.cast_pow,Real.log_pow] at hm
  rw [rate,Nat.cast_one,one_mul,zero_add]
  refine (mul_le_mul_of_nonneg_left h1 (H.positive D)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hw
    (Nat.cast_nonneg _)).trans (le_max_left _ _)) (Real.log_natCast_nonneg _)


end
end Ledger
