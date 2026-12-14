import CrossingProof.PageSize
import CrossingProof.ReadPages

/- Chapter 8. §8.7. The profile can be recovered from at most H₀ pages. Count their padded lists, including a padding symbol distinct from all pages, and overcount by allowing all orders. -/
set_option autoImplicit false
set_option maxHeartbeats 1790000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)


variable [s.Ample]
lemma page_card : Nat.card B.Page + 1 ≤ 2^(s.B 450000) := by
  have a := Nat.card_le_card_of_injective B.pageCode.encNat B.pageCode.encNat.injective
  rw [Nat.card_fin] at a
  have h : B.pageCode.len + 1 ≤ s.B 450000 := by
    have e := B.page_len
    polycost s
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) h)
  rw [pow_succ]
  rw [mul_two]
  exact Nat.add_le_add a (Nat.pow_pos (by decide))

lemma profile_count (x : s.Input) :
    Nat.card (B.Selected x) ≤ 2^(allowance s * s.B 450000) := by
  let e (p : B.Selected x) := p.val.pages
  have inj : Function.Injective e := fun _ _ h => Subtype.ext (Profile.pages_inj h)
  have le (p) : (e p).card ≤ allowance s := p.val.pages_card.le.trans p.property.size
  refine (Grammar.finite_card_soup inj le).2.trans ?_
  rw [mul_comm (allowance s),pow_mul (2:ℕ) (s.B 450000)]
  exact Nat.pow_le_pow_left B.page_card _

end SumProductProof.Second.Book

end

