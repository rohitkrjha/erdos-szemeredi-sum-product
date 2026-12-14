import JetTranslation
import IntegralArrays
import DyadicPlan

/- The dyadic row bound for Taylor interpolation includes the
entire common denominator. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace JetHeights
noncomputable section
open Classical Finset JetRecurrence JetTranslation IntegralArrays DyadicPlan

variable {ι : Type} [Fintype ι] {q c r k j h a z m b : ℕ} {t : ℤ}

def fee (c q z a : ℕ) := c*q*(c*(c+2)*z^4 + (a+4)*z)

lemma basic (hm : m ≤ 2^a) (ht : t.natAbs ≤ 2^a) {d : ℕ}
    (hd : m.factorial ≤ 2^d) (b : ℕ) :
    Good ((d+a+4)*(m*b)) (matrix m b t) := by
  refine ⟨?_,det _ _ _⟩
  intro u
  have hp : 1 ≤ (2:ℕ)^a := Nat.one_le_pow _ _ (by decide)
  have hs : t.natAbs + 2*m+1 ≤ 2^a * 4 := by omega
  have hh : 2*m.factorial*(t.natAbs+2*m+1) ≤ 2^(d+a+3) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) hs).trans_eq ?_
    rw [pow_add,pow_add]
    ring
  refine (sum_le_card_nsmul _ _ _ (fun v _ => (upper t u v).trans (Nat.pow_le_pow_left hh _))).trans ?_
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,smul_eq_mul]
  refine (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=m*b)).le).trans_eq ?_
  rw [← pow_mul,← pow_add]
  congr 1
  ring

lemma factorial (hz : 0 < z) (c : ℕ) :
    (c*z^2).factorial ≤ 2^(c*(c+2)*z^3) := by
  have hc : c ≤ 2^(c*z) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hz))
  have h : c*z^2 ≤ 2^((c+2)*z) := by
    refine (Nat.mul_le_mul hc (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2)).trans_eq ?_
    rw [← pow_mul,← pow_add]
    congr 1
    ring
  refine (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left h _).trans_eq ?_)
  rw [← pow_mul]
  congr 1
  ring

lemma pay (hz : 0 < z) (hd : z ∣ q) (hm : c*z^2 ≤ 2^a) (ht : t.natAbs ≤ 2^a) :
    Good (fee c q z a) (matrix (c*z^2) (q/z) t) := by
  refine up (basic hm ht (factorial hz c) _) ?_
  unfold fee
  calc
    _ = c*(z*(q/z))*(c*(c+2)*z^4+(a+4)*z) := by ring
    _ ≤ _ := by rw [Nat.mul_div_cancel' hd]

lemma balanced (h : ℕ) : (∑ k ∈ range h, (2:ℕ)^(4*window k h)) + 1 ≤ 4^h := by
  induction h using Nat.twoStepInduction with
  | zero => simp
  | one => simp [window]
  | more h ih _ =>
    rw [sum_range_succ,sum_range_succ',pow_succ,pow_succ]
    have hw : ∀ k ∈ range h, (2:ℕ)^(4*window (k+1) (h+2)) = 16*2^(4*window k h) := by
      intro k hk
      rw [mem_range] at hk
      rw [show 4*window (k+1) (h+2) = 4+4*window k h by unfold window; omega,pow_add]
      rfl
    rw [sum_congr rfl hw,← mul_sum,show window 0 (h+2) = 0 by simp [window],
      show window (h+1) (h+2) = 0 by unfold window; omega]
    simp only [mul_zero,pow_zero]
    omega

lemma powers (r h : ℕ) :
    ∑ k ∈ range h, divisor r k h ^ 4 ≤ (2^r)^4 * 4^h := by
  have hs : (∑ k ∈ range h, (2:ℕ)^(4*window k h)) ≤ 4^h := by
    have := balanced h; omega
  refine le_trans ?_ (Nat.mul_le_mul_left _ hs)
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  rw [divisor,pow_add,mul_pow,← pow_mul (2:ℕ) (window k h) 4,mul_comm (window k h)]

def rate (ι : Type) [Fintype ι] := 8 * width ι
def tick (ι : Type) [Fintype ι] (c q r k h : ℕ) :=
  fee c q (divisor r k h) (rate ι * unitSize r k)
def cycle (ι : Type) [Fintype ι] (c : ℕ) := c * (c*(c+2)+rate ι+4)

lemma high (ι : Type) [Fintype ι] (r k : ℕ) (hj : j < turns ι) :
    side ι r k (j+1) ≤ 2^(rate ι * unitSize r k) := by
  unfold side jump
  rw [← pow_mul,mul_comm (2 * _),← mul_assoc]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_right
  unfold rate
  unfold turns at hj
  omega

lemma steps (ι : Type) [Fintype ι] (hr : 0 < r) (hc : c ≤ 2^r) (hk : k < h)
    (hj : j < turns ι) (hq : 2^(r+h) ∣ q) (ht : t.natAbs ≤ side ι r k (j+1)) :
    Good (tick ι c q r k h) (matrix (nodes c r k h) (q/divisor r k h) t) :=
  pay (DyadicPlan.positive _ _ _) ((divides r hk).trans hq)
    ((nodes_le ι hr hc _ _ _).trans (high ι _ _ hj))
    (ht.trans (high ι _ _ hj))

theorem total_fee (ι : Type) [Fintype ι] (hr : 0 < r) (h c q : ℕ) :
    ∑ k ∈ range h, tick ι c q r k h ≤ cycle ι c * q * (2^r)^4 * unitSize r h := by
  have hu k : 1 ≤ unitSize r k := (hr.trans_le (Nat.le_add_right _ _)).trans_le (big hr _)
  have h1 : (∑ k ∈ range h, divisor r k h ^ 4) ≤ (2^r)^4 * unitSize r h := by
    refine (powers _ _).trans (Nat.mul_le_mul_left _ ?_)
    exact Nat.le_mul_of_pos_left _ hr
  have h2 : (∑ k ∈ range h, divisor r k h * unitSize r k) ≤ (2^r)^4 * unitSize r h := by
    refine (total _ _).trans (Nat.mul_le_mul_right _ ?_)
    simpa using Nat.pow_le_pow_right (show 0 < (2:ℕ)^r by positivity) (show 1 ≤ 4 by decide)
  calc
    _ ≤ ∑ k ∈ range h, c*q*(c*(c+2)*divisor r k h^4 +
          (rate ι+4)*(divisor r k h*unitSize r k)) := by
      apply sum_le_sum
      intro k _
      unfold tick fee
      apply Nat.mul_le_mul_left
      apply Nat.add_le_add_left
      rw [mul_comm (divisor _ _ _),← mul_assoc]
      apply Nat.mul_le_mul_right
      rw [add_mul]
      have := hu k; omega
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
      exact (Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2))).trans_eq (by unfold cycle; ring)

end
end JetHeights
