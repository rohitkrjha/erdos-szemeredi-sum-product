import CrossingProof.PartialProducts
import CrossingProof.SignBits
import CrossingProof.TruthTests

/- Chapter 8. §8.3. Explicit costs per integer digit, and comparisons that handle either sign. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}
variable {x y : σ → ℤ} {n : ℕ}

namespace Digits
lemma add (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (b : ∀ s, (x s + y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+2)) (fun s => x s + y s) := by
  refine of_low (((h.low (n+2)).add (g.low (n+2))).mono ?_) b
  exact le_of_eq (by ring)
lemma sub (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (b : ∀ s, (x s - y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+3)) (fun s => x s - y s) := by
  refine of_low (((h.low (n+2)).sub (g.low (n+2))).mono ?_) b
  exact le_of_eq (by ring)
lemma mul (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (b : ∀ s, (x s * y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+3*(n+2))) (fun s => x s * y s) := by
  refine of_low (((h.low (n+2)).mul (g.low (n+2))).mono ?_) b
  exact le_of_eq (by ring)
lemma lt (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (p : ∀ s, (x s).natAbs ≤ 2^n) (q : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) (fun s => x s < y s) := by
  have b (s) : (x s - y s).natAbs ≤ 2^(n+1) := by
    rw [pow_succ,mul_two]
    exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add (p s) (q s))
  exact ((h.sub g _ b).sign_test _ b).congr fun _ => sub_neg
lemma le (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (p : ∀ s, (x s).natAbs ≤ 2^n) (q : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) (fun s => x s ≤ y s) := by
  rw [add_comm k l]
  exact (g.lt h n q p).not.congr fun _ => not_lt
end Digits

def NDigits (w : ℕ) (S : Signals σ) (k : ℕ) (z : σ → ℕ) :=
  Digits w S k (fun s => (z s : ℤ))

namespace NDigits
variable {a b : σ → ℕ}

lemma cast (h : NDigits w S k a) : Digits w S k (fun s => (a s : ℤ)) := h
lemma mono (h : NDigits w S k a) (e : k ≤ l) : NDigits w S l a := h.cast.mono e
lemma const (a : ℕ) : NDigits w S k (fun _ => a) := Digits.const a
lemma testBit (h : NDigits w S k a) (i : ℕ) : Bit w S k (fun s => (a s).testBit i) := h.cast i
lemma add (h : NDigits w S k a) (g : NDigits w S l b) (n : ℕ)
    (r : ∀ s, a s + b s ≤ 2^n) :
    NDigits w S ((n+2)*(k+l+2)) (fun s => a s + b s) := by
  simp only [NDigits,Nat.cast_add]
  exact h.cast.add g.cast n (by intro s; rw [← Nat.cast_add,Int.natAbs_natCast]; exact r s)
lemma mul (h : NDigits w S k a) (g : NDigits w S l b) (n : ℕ)
    (r : ∀ s, a s * b s ≤ 2^n) :
    NDigits w S ((n+2)*(k+l+3*(n+2))) (fun s => a s * b s) := by
  simp only [NDigits,Nat.cast_mul]
  exact h.cast.mul g.cast n (by intro s; rw [← Nat.cast_mul,Int.natAbs_natCast]; exact r s)
lemma lt (h : NDigits w S k a) (g : NDigits w S l b) (n : ℕ)
    (p : ∀ s, a s ≤ 2^n) (q : ∀ s, b s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) (fun s => a s < b s) := by
  simpa using h.cast.lt g.cast n (fun s => by simpa using p s) (fun s => by simpa using q s)
lemma le (h : NDigits w S k a) (g : NDigits w S l b) (n : ℕ)
    (p : ∀ s, a s ≤ 2^n) (q : ∀ s, b s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) (fun s => a s ≤ b s) := by
  simpa using h.cast.le g.cast n (fun s => by simpa using p s) (fun s => by simpa using q s)
end NDigits

end SumProductProof

end

