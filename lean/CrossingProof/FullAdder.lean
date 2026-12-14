import CrossingProof.LowBits

/- Chapter 8. §8.3. Two gates per position implement binary addition with an incoming carry. This works on signed integers too. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}
variable {x y : σ → ℤ} {n : ℕ}

namespace Low

private def sumBit (a b c : Bool) := xor a (xor b c)
private def nextBit (a b c : Bool) := (a && b) || (b && c) || (a && c)

private lemma full_adder (r t : ℤ) (c : Bool) :
    Int.bit (sumBit r.bodd t.bodd c)
      (r.div2 + t.div2 + (nextBit r.bodd t.bodd c).toNat) = r + t + c.toNat := by
  have hr := Int.bodd_add_div2 r
  have ht := Int.bodd_add_div2 t
  cases er : r.bodd <;> cases et : t.bodd <;> cases c <;>
    simp [Int.bit_val, sumBit, nextBit, er, et] at * <;> omega

lemma add_carry {a : σ → Bool} (h : Low w S k n x) (g : Low w S l n y) (b : Bit w S m a) :
    Low w S (k+l+m+2*n) n (fun s => x s + y s + (a s).toNat) := by
  induction n generalizing S k l m x y a with
  | zero => exact empty
  | succ n ih =>
    let T := lowBits (n+1) x ∪ lowBits (n+1) y ∪ {a}
    have p : Low w T 0 (n+1) x := input (Set.subset_union_left.trans Set.subset_union_left)
    have q : Low w T 0 (n+1) y := input (Set.subset_union_right.trans Set.subset_union_left)
    have r : Bit w T 0 a := .input (.inr rfl)
    have head := p.bodd.map₃ q.bodd r sumBit
    have tail := ih p.div2 q.div2 (p.bodd.map₃ q.bodd r nextBit)
    have joined := (prepend head tail).after ((Makes.union h g).union b)
    exact (joined.congr (fun s => full_adder ..)).mono (by omega)

lemma add (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+2*n) n (fun s => x s + y s) := by
  simpa using h.add_carry g (.const (k:=0) false)
lemma complement (h : Low w S k n x) : Low w S (k+n) n (fun s => (x s).lnot) := by
  have p : Low w (lowBits n x) 0 n x := input Set.Subset.rfl
  apply after _ h
  refine (assemble (k:=1) (fun i hi => ?_)).mono (by simp)
  exact (p.bit hi).not.congr (fun _ => (Int.testBit_lnot ..).symm)
lemma sub (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+3*n) n (fun s => x s - y s) := by
  refine ((h.add_carry g.complement (.const (k:=0) true)).congr ?_).mono (by omega)
  intro s
  cases y s <;> simp [Int.lnot] <;> omega

end Low

end SumProductProof

end

