import CrossingProof.LowBits

/- Chapter 8. §8.3. A high bit is exactly the sign once an absolute bound is known. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}
variable {x y : σ → ℤ} {n : ℕ}

lemma testBit_hi {z : ℤ} {i} (hz : z.natAbs ≤ 2^n) (hi : n < i) :
    z.testBit i = decide (z < 0) := by
  have b := hz.trans_lt (Nat.pow_lt_pow_right (by decide) hi)
  cases z with
  | ofNat a =>
    rw [decide_eq_false (not_lt.mpr (show 0 ≤ Int.ofNat a from Int.natCast_nonneg a))]
    exact Nat.testBit_lt_two_pow (show a < 2^i from b)
  | negSucc a =>
    have q : a < 2^i := by omega
    simp [Int.testBit,Nat.testBit_lt_two_pow q]

namespace Digits
lemma mono (h : Digits w S k x) (e : k ≤ l) : Digits w S l x := fun i => (h i).mono e
lemma widen (h : Digits w S k x) (e : w ≤ l) : Digits l S k x := fun i => (h i).widen e
lemma more (h : Digits w S k x) (e : S ⊆ D) : Digits w D k x := fun i => (h i).more e
lemma const (a : ℤ) : Digits w S k (fun _ => a) := fun _ => Bit.const _
lemma congr (h : Digits w S k x) (e : ∀ s, x s = y s) : Digits w S k y := (funext e : x = y) ▸ h
lemma after (h : Digits w D k x) (a : Makes w S l D) : Digits w S (l+k) x :=
  fun i => (h i).after a
lemma low (h : Digits w S k x) (n : ℕ) : Low w S (n*k) n x := .assemble fun i _ => h i

lemma of_small (h : ∀ i < n+2, Bit w S k (fun s => (x s).testBit i))
    (b : ∀ s, (x s).natAbs ≤ 2^n) : Digits w S k x := by
  intro i
  by_cases hi : i < n+2
  · exact h i hi
  exact (h (n+1) (by omega)).congr fun s => by
    rw [testBit_hi (b s) (by omega),testBit_hi (b s) (by omega)]

lemma of_low (h : Low w S k (n+2) x) (b : ∀ s, (x s).natAbs ≤ 2^n) : Digits w S k x :=
  of_small (fun _ => h.bit) b
lemma sign_test (h : Digits w S k x) (n : ℕ) (b : ∀ s, (x s).natAbs ≤ 2^n) :
    Test w S k (fun s => x s < 0) := by
  refine (h (n+1)).test.congr fun s => ?_
  simp [testBit_hi (b s) (Nat.lt_succ_self n)]
lemma ite {P : σ → Prop} [DecidablePred P] (h : Test w S k P)
    (g : Digits w S l x) (u : Digits w S m y) :
    Digits w S (k+l+m+1) (fun s => if P s then x s else y s) :=
  fun i => (Bit.ite h (g i) (u i)).congr (by intro s; by_cases hs : P s <;> simp [hs])

end Digits

end SumProductProof

end

