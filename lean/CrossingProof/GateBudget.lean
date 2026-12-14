import CrossingProof.StructuredLabels

/- Chapter 8. §8.3. Separate the width of each wire bundle from its total gate cost. This sharpens the graded cost calculation for the application in §8.6. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Graded

structure Budget where
  w : ℕ
  fuel : ℕ → ℕ
  big : ∀ n, 4096 ≤ fuel n
  span : ℕ → ℕ
  same : span 0 = fuel 0
  thin : ∀ n, span n ≤ fuel n
  step : ∀ n, 2*span n ≤ span (n+1)
  grow : ∀ n, 64*span n * (64*fuel n) < fuel (n+1)

structure Source (σ : Type) where
  b : Budget
  inputs : Signals σ

variable {σ α : Type}

structure Recognize (b : Budget) (n : ℕ) (c : Codec α) : Prop where
  fast : c.Fast b.w (b.fuel n)

structure Access (S : Source σ) (n : ℕ) (c : Codec α) (x : σ → α) : Prop where
  len : c.len ≤ S.b.span n
  easy : c.Easy S.b.w S.inputs (S.b.fuel n) x

structure Query (S : Source σ) (n : ℕ) (P : σ → Prop) : Prop where
  test : Test S.b.w S.inputs (S.b.fuel n) P

namespace Budget
variable (b : Budget)

def poly (w B : ℕ) (h : 4096 ≤ B) : Budget where
  w := w
  fuel n := B^(4^n)
  big n := h.trans (Nat.le_self_pow (by positivity) B)
  span n := B^(4^n)
  same := rfl
  thin _ := le_rfl
  step n := by
    let x := B^(4^n)
    have hx : 4096 ≤ x := h.trans (Nat.le_self_pow (by positivity) B)
    rw [pow_succ 4 n,pow_mul]
    exact (Nat.mul_le_mul_right x (show 2 ≤ x by omega)).trans
      (by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide))
  grow n := by
    let x := B^(4^n)
    have hx : 4096 ≤ x := h.trans (Nat.le_self_pow (by positivity) B)
    have hi : 64*x < x^2 := by
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    rw [pow_succ 4 n,pow_mul,show 4 = 2+2 by decide,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hi hi

lemma span_mono : Monotone b.span := monotone_nat_of_le_succ fun n => by
  have := b.step n
  omega
lemma floor (n) : b.fuel 0 ≤ b.span n := b.same ▸ b.span_mono (Nat.zero_le n)
lemma wide (n) : 4096 ≤ b.span n := (b.big 0).trans (b.floor n)
lemma jump (n : ℕ) : 4096 * b.fuel n ≤ b.fuel (n+1) := by
  have h : 64 ≤ 64*b.span n := Nat.le_mul_of_pos_right _ (by have := b.wide n; omega)
  have e := (Nat.mul_le_mul_right (64*b.fuel n) h).trans (b.grow n).le
  rw [← mul_assoc] at e
  exact e

lemma mono : Monotone b.fuel := monotone_nat_of_le_succ fun n => by
  have := b.jump n
  omega
lemma base (n) : b.fuel 0 ≤ b.fuel n := b.mono (Nat.zero_le _)

lemma cost {n x y} (hx : 4096 ≤ b.span n → x ≤ 64*b.span n)
    (hy : 4096 ≤ b.fuel n → y ≤ 64*b.fuel n) : x*y < b.fuel (n+1) :=
  (Nat.mul_le_mul (hx (b.wide n)) (hy (b.big n))).trans_lt (b.grow n)

lemma widths (n m) : b.span n + b.span m ≤ b.span (max n m + 1) := by
  have := b.span_mono (le_max_left n m)
  have := b.span_mono (le_max_right n m)
  have := b.step (max n m)
  omega

lemma add_two (n m) : b.fuel n + b.fuel m + 1 ≤ b.fuel (max n m+1) := by
  have := b.mono (le_max_left n m)
  have := b.mono (le_max_right n m)
  have := b.big n
  have := b.jump (max n m)
  omega

lemma add_three (n m l) :
    b.fuel n + b.fuel m + b.fuel l + 1 ≤ b.fuel (max n (max m l)+1) := by
  have := b.mono (le_max_left n (max m l))
  have := b.mono (le_max_right n (max m l))
  have := b.mono (le_max_left m l)
  have := b.mono (le_max_right m l)
  have := b.big n
  have := b.jump (max n (max m l))
  omega
lemma repeats (n) {k} (hk : k ≤ b.fuel 0) : k*(b.fuel n+1) ≤ b.fuel (n+1) :=
  (b.cost (by have := b.floor n; omega) (by omega)).le
end Budget

end SumProductProof.Graded

end

