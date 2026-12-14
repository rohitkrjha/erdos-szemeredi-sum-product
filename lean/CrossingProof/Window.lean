import CrossingProof.TwoErrors

/- Chapter 8. §8.2. Split the terms by their exponent before recovering the two integer corrections. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

variable {I : Type} [Fintype I] {b w l h m : ℕ}

abbrev Window (e : I → ℤ) (l h : ℕ) := {i // -(l:ℤ) ≤ e i ∧ e i ≤ h}

lemma clip (x : ℤ) (e : I → ℤ) (f : I → ℝ) (hx : |x| ≤ 2^b)
    (a : ∀ i, Above (e i) (f i)) (u : ∀ i, Below (e i+b) (f i))
    (c : Fintype.card I ≤ 2^w) (size : b+w+2 ≤ m) (ha : Almost (l+h) x (∑ i, f i)) :
    ∃ y z : ℤ, |y| ≤ 2^m ∧ |z| ≤ 2^m ∧
      (x:ℝ) = (∑ i : Window e l h, f i) +
        ((2:ℝ)^(-(l:ℤ))*y + (2:ℝ)^(h:ℤ)*z) := by
  let lo i := if e i < -(l:ℤ) then f i else 0
  let hi i := if (h:ℤ) < e i then f i else 0
  let pick i := if -(l:ℤ) ≤ e i ∧ e i ≤ h then f i else 0
  have eq : (∑ i : Window e l h, f i) = ∑ i, pick i := by
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · exact fun i g => ite_eq_right fun he => g ⟨⟨_,he⟩,rfl⟩
    · exact fun i => (ite_eq_left i.property).symm
  rw [eq]
  have eq' : (∑ i, f i) = (∑ i, pick i) + (∑ i,lo i) + ∑ i,hi i := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [pick,lo,hi]
    split_ifs <;> first | omega | simp
  rw [eq'] at ha
  refine residual (b := b+w) (hx.trans (pow_le_pow_right₀ (by decide)
    (Nat.le_add_right ..))) size ?_ ?_ ?_ ?_ ha
  · apply Above.sum
    intro i
    unfold pick
    split
    next he => exact (a i).mono he.1
    exact Above.zero _
  · rw [show (h:ℤ)+↑(b+w) = w+((h:ℤ)+b) by omega]
    refine Below.sum (fun i => ?_) c
    unfold pick
    split
    · exact (u i).mono (by omega)
    exact Below.zero _
  · rw [show -(l:ℤ)+↑(b+w) = w+(-(l:ℤ)+b) by omega]
    refine Below.sum (fun i => ?_) c
    unfold lo
    split
    · exact (u i).mono (by omega)
    exact Below.zero _
  apply Above.sum
  intro i
  unfold hi
  split
  · exact (a i).mono (by omega)
  exact Above.zero _

end SumProductProof.Patch

end

