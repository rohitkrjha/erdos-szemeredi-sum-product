import CrossingProof.ModuloTwo

/- Chapter 8. §8.4. The three additive cutoffs. With the lower shift bound and at most N parts, even allowing every negative shift, very high shifts can occur at most N/B times. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
open Classical
namespace SumProductProof

open Finset
variable {I : Type}

variable [Fintype I]
def Clip (B L u N : ℕ) (d : ℤ) (e : I → ℤ) : Prop :=
  -(L:ℤ)*u*N ≤ d ∧ B * #{i | 2*e i ≤ -(L:ℤ)*u} ≤ N ∧ d + ∑ i, e i ≤ 0
instance (B L u N : ℕ) (d : ℤ) (e : I → ℤ) : Decidable (Clip B L u N d e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

namespace Clip
variable {B L u N : ℕ} {d : ℤ} {e : I → ℤ} (h : Clip B L u N d e)
    (shift : ∀ i, -(L:ℤ)*u ≤ e i) (parts : Fintype.card I ≤ N)
include h shift parts

lemma lower : -2*(L:ℤ)*u*N ≤ d + ∑ i, e i := by
  have g := sum_le_sum (s:=univ) fun i _ => shift i
  rw [sum_const,card_univ,nsmul_eq_mul] at g
  have a := mul_le_mul_of_nonneg_left
    (show (Fintype.card I:ℤ) ≤ N by exact_mod_cast parts) (show 0 ≤ (L:ℤ)*u by positivity)
  linarith [h.1]

lemma high_bound (hl : 0 < L) (hu : 0 < u) :
    B * #{i | 4*(B:ℤ)*L*u ≤ e i} ≤ N := by
  let t := 4*(B:ℤ)*L*u
  have bound (i) : (if t ≤ e i then t else 0) ≤ e i + (L:ℤ)*u := by
    split <;> linarith [shift i,show 0 ≤ (L:ℤ)*u by positivity]
  have g := sum_le_sum (s:=univ) fun i _ => bound i
  rw [← sum_filter,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ] at g
  dsimp [t] at g
  have a := mul_le_mul_of_nonneg_left
    (show (Fintype.card I:ℤ) ≤ N by exact_mod_cast parts) (show 0 ≤ (L:ℤ)*u by positivity)
  rw [← Int.ofNat_le,Int.natCast_mul]
  apply le_of_mul_le_mul_left _ (show 0 < 4*(L:ℤ)*u by positivity)
  linarith [h.1,h.2.2,show 0 ≤ (L:ℤ)*u*N by positivity]
end Clip

end SumProductProof

end

