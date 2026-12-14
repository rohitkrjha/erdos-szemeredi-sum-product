import ClosedBounds

/- Binary summation incurs one rounding term. It disappears after
taking an arbitrarily long power. -/
set_option autoImplicit false
set_option maxHeartbeats 815000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X I : Type} [Finite X] [Fintype I] {B : Board S X}
    {H : Book S} {p : ℕ} {ρ a : ℝ} {R : S → S → Prop} {D : Finset S}

lemma Tight.binary (hD : D.Nonempty) (hs : B.supp ⊆ D) (hr : Inside D R)
    (k : ℕ) (f : Fin (2^k) → X → ℤ) (hf : ∀ j, Tight H p ρ R B (f j) a) :
    Tight H p ρ R B (∑ j, f j) (a + k*H.toll D) := by
  induction k with
  | zero => simpa using hf 0
  | succ k ih =>
    have h (f : Fin (2^k + 2^k) → X → ℤ) (hf : ∀ j, Tight H p ρ R B (f j) a) :
        Tight H p ρ R B (∑ j, f j) (a + ((k:ℝ)+1)*H.toll D) := by
      rw [Fin.sum_univ_add,add_mul,one_mul,← add_assoc]
      exact (ih _ (fun i => hf (Fin.castAdd _ i))).add
        (ih _ (fun i => hf (Fin.natAdd _ i))) hD hs hr
    revert f
    rw [pow_succ,mul_two,Nat.cast_succ]
    exact h


lemma Tight.rounded (hD : D.Nonempty) (hs : B.supp ⊆ D) (hr : Inside D R)
    (f : I → X → ℤ) (hf : ∀ j, Tight H p ρ R B (f j) a) :
    Tight H p ρ R B (∑ j, f j) (a+H.width D*log (Fintype.card I)+H.toll D) := by
  let m := Fintype.card I
  have he : Fintype.card I ≤ Fintype.card (Fin (2^(m.log2+1))) := by
    rw [Fintype.card_fin]
    exact Nat.lt_log2_self.le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  let g := Function.extend e f 0
  have hg : ∀ i ∉ Set.range e, g i = 0 := fun i hi => Function.extend_apply' _ _ _ hi
  have hh (i : I) : f i = g (e i) := (e.injective.extend_apply f 0 i).symm
  rw [Fintype.sum_of_injective _ e.injective f g hg hh]
  have hk (j) : Tight H p ρ R B (g j) a := by
    by_cases h : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      rw [← hh]
      exact hf _
    rw [hg j h]
    exact Tight.zero H p ρ R B a
  have hl : (m.log2:ℝ) * log 2 ≤ log (Fintype.card I) := by
    by_cases h : m = 0
    · change _ ≤ log m
      simp [h]
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.log2_self_le h)
  apply (Tight.binary hD hs hr _ g hk).mono
  rw [Nat.cast_succ]
  unfold Book.toll
  linarith only [mul_le_mul_of_nonneg_left hl (H.positive D)]


end
end Ledger
