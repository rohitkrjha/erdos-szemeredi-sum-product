import CrossingProof.BriefSpec

/- Chapter 8. §8.6. All list entries can be produced simultaneously. Count every destination, signed digit and threshold bit separately. -/
set_option autoImplicit false
set_option maxHeartbeats 1680000
noncomputable section
open Classical
namespace SumProductProof.Soup

variable {s : Scale} {σ : Type}

variable {A : Soup s} {c : Codec A.Coord} {D : Signals σ} {q : σ → A.Coord → ℤ}
variable (u : A.Listing c D q)

def signals (A : Soup s) (c : Codec A.Coord) (dst : σ → A.Coord) (z : σ → ℤ) (n : ℕ) :=
  c.ofFn dst ∪ {fun t => A.threshold (dst t)} ∪ lowBits (n+2) z

lemma make_slot (zero : ∀ i, A.threshold i = false) {dst : σ → A.Coord} {z : σ → ℤ}
    (a : c.Easy (smallArity s) D (bitBudget s) dst)
    (b : Digits (smallArity s) D (bitBudget s) z) (n : ℕ) :
    Makes (smallArity s) D (c.len*bitBudget s+1+(n+2)*bitBudget s)
      (signals A c dst z n) := by
  have h : Bit (smallArity s) D 1 (fun t => A.threshold (dst t)) :=
    (Bit.const false).congr (fun _ => (zero _).symm)
  exact (a.make.union h).union (b.low _)

def Listing.out := ⋃ i, signals A c (u.dst i) (u.amt i) (shortWidth s)

variable [s.Ample]
lemma Listing.compute (zero : ∀ i, A.threshold i = false) (e : c.len ≤ shortWidth s) :
    Makes (smallArity s) D (s.B 120000) u.out := by
  refine (Makes.iUnion (fun i => make_slot zero (u.slot i) (u.bits i) (shortWidth s))).mono ?_
  have t := u.count
  unfold shortWidth bitBudget at *
  polycost s

end SumProductProof.Soup

end

