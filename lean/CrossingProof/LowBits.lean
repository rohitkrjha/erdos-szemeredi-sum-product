import CrossingProof.BooleanGates

/- Chapter 8. §8.3. Low-order bits of integers. Simultaneous output permits sharing all carries. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}
variable {x y : σ → ℤ} {n : ℕ}

def Digits (w : ℕ) (S : Signals σ) (k : ℕ) (x : σ → ℤ) :=
  ∀ i, Bit w S k (fun s => (x s).testBit i)

def lowBits (n : ℕ) (x : σ → ℤ) : Signals σ :=
  Set.range (fun i : Fin n => fun s => (x s).testBit i.val)
def Low (w : ℕ) (S : Signals σ) (k n : ℕ) (x : σ → ℤ) := Makes w S k (lowBits n x)

namespace Low

lemma mono (h : Low w S k n x) (e : k ≤ l) : Low w S l n x := Makes.mono h e
lemma after (h : Low w D k n x) (a : Makes w S l D) : Low w S (l+k) n x := a.trans h
lemma congr (h : Low w S k n x) (e : ∀ s, x s = y s) : Low w S k n y := (funext e : x = y) ▸ h
lemma empty : Low w S k 0 x := Makes.stop (by rintro _ ⟨i,_⟩; exact i.elim0)
lemma input (a : lowBits n x ⊆ S) : Low w S k n x := Makes.refl.sub a
lemma const (a : ℤ) : Low w S k n (fun _ => a) := by
  apply Makes.stop
  rintro _ ⟨i,rfl⟩
  exact .inr ⟨a.testBit i,rfl⟩

lemma cut (h : Low w S k n x) (e : m ≤ n) : Low w S k m x :=
  Makes.sub h (by rintro _ ⟨i,rfl⟩; exact ⟨i.castLE e,rfl⟩)
lemma bit (h : Low w S k n x) {i} (e : i < n) :
    Bit w S k (fun s => (x s).testBit i) := Makes.bit h ⟨⟨i,e⟩,rfl⟩
lemma assemble (a : ∀ i < n, Bit w S k (fun s => (x s).testBit i)) :
    Low w S (n*k) n x := by
  simpa [Low,lowBits] using Makes.range (fun i : Fin n => a i i.isLt)

lemma bodd (h : Low w S k (n+1) x) : Bit w S k (fun s => (x s).bodd) := by
  apply (h.bit (Nat.zero_lt_succ _)).congr
  intro s
  simpa only [Int.bit_decomp] using Int.testBit_bit_zero (x s).bodd (x s).div2
lemma div2 (h : Low w S k (n+1) x) : Low w S k n (fun s => (x s).div2) := by
  apply Makes.sub h
  rintro _ ⟨i,rfl⟩
  refine ⟨i.succ,funext fun s => ?_⟩
  simpa only [Fin.val_succ,Int.bit_decomp] using Int.testBit_bit_succ i (x s).bodd (x s).div2
lemma prepend {a : σ → Bool} (h : Bit w S l a) (g : Low w S k n x) :
    Low w S (l+k) (n+1) (fun s => Int.bit (a s) (x s)) := by
  apply (Makes.union h g).sub
  rintro _ ⟨i,rfl⟩
  cases i using Fin.cases with
  | zero => exact .inl (Set.mem_singleton_iff.mpr (funext fun s => Int.testBit_bit_zero ..))
  | succ j => exact .inr ⟨j, funext fun s => (Int.testBit_bit_succ ..).symm⟩

end Low

end SumProductProof

end

