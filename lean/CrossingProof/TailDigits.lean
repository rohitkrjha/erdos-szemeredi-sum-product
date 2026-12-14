import CrossingProof.DecodeSlices

/- Chapter 8. §8.2. Correcting an endpoint with an arbitrary digit table consumes the larger width only on the outer exponent bands. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

variable {K M L H w s : ℕ}

lemma terminal_digits (hs : 0 < s) (hk : s ≤ 4*K) (g : Bdy w s → ℤ)
    (bound : ∀ x, |g x| ≤ 2^(M*w))
    (e : ℤ) (h : e = -((L*w : ℕ) : ℤ) ∨ e = ((H*w : ℕ) : ℤ)) :
    ∃ p : Fin (M*w+1) → Piece s, (∀ i, (p i).Bounds K M L H w) ∧
      ∀ x, (2:ℝ)^e * g x = ∑ i, (p i).term x := by
  obtain ⟨p,width,power,eq⟩ := (wide g hs).expand e _ bound
  have size : 3*(2*w*s)+2*w ≤ 1000*(K+1)*w := calc
    _ ≤ 3*(2*w*(4*K))+2*w := by gcongr
    _ = 24*(K*w)+2*w := by ring
    _ ≤ _ := by rw [mul_assoc 1000,add_mul,one_mul]; omega
  refine ⟨p,fun i => ?_,eq⟩
  have le : (i.val:ℤ) ≤ (M:ℤ)*w := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have lo : 0 ≤ (L:ℤ)*w := by positivity
  have hi : 0 ≤ (H:ℤ)*w := by positivity
  rw [Nat.cast_mul,Nat.cast_mul] at h
  refine ⟨?_,?_,(width i).mono size,?_⟩
  · rw [power,neg_mul];omega
  · rw [power,add_mul];omega
  · rw [power,add_mul,neg_mul]
    intro a b
    exact False.elim (by omega)

end SumProductProof.Patch

end

