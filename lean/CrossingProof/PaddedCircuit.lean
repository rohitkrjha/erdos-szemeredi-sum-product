import CrossingProof.TotalCircuit
import CrossingProof.PadListing

/- Chapter 8. §8.6. The zero-extended postings implement the fixed-width format of the host. Including the padded digits in the cost still satisfies its gate bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1680000
noncomputable section
open Classical
namespace SumProductProof.Soup

variable {s : Scale} {σ : Type}

variable {A : Soup s} {c : Codec A.Coord} {D : Signals σ} {q : σ → A.Coord → ℤ}
variable (u : A.Listing c D q)

variable [s.Ample]
lemma Listing.padded (zero : ∀ i, A.threshold i = false) (e : c.len ≤ shortWidth s) :
    Makes (fan s) D (s.B 3000000) (u.pad.outputs c) := by
  refine ((Makes.iUnion (fun j =>
    make_slot zero (u.fixed j).1 (u.fixed j).2 (fields s))).widen
      (s.B_mono (show 400 ≤ 2500 by decide))).mono ?_
  rw [Nat.card_fin]
  unfold shortWidth at e
  unfold bitBudget fields
  polycost s

lemma Brief.bounded (b : A.Brief) : A.Bounded := by
  have width : shortWidth s ≤ fields s := s.B_mono (by decide)
  have ar : smallArity s ≤ fan s := s.B_mono (by decide)
  refine ⟨⟨b.row,b.coord,b.row_len.trans width,b.coord_len.trans width,
    (b.row_fast.widen ar).mono (s.B_mono (by decide)),
    fun t => (b.exp_small t).trans (Nat.pow_le_pow_right (by decide) width),
    b.entries.pad,b.inputs.pad,?_,
    (b.inputs.padded b.zero b.coord_len).mono (s.B_mono (by decide))⟩⟩
  refine (((b.entries.padded b.zero b.coord_len).union ((b.wt_bits.widen ar).low 2)).union
    ((b.exp_bits.widen ar).low (fields s+2))).mono ?_
  unfold bitBudget fields
  polycost s

end SumProductProof.Soup

end

