import RootBounds

/- Chapter 7. Use the evaluation matrix for low powers. Diagonal operators represented there by integer matrices form a ring and have integral trace. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}

open Matrix

abbrev Row (d : ℕ) := Fin (d+1) → ℝ
abbrev V (d : ℕ) := vandermonde (pt d)

def alg (d : ℕ) : Subring (Row d) where
  carrier := {x | ∃ M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ,
    diagonal x * V d = V d * M.map (Int.castRingHom ℝ)}
  zero_mem' := ⟨0,by simp⟩
  one_mem' := ⟨1,by simp⟩
  add_mem' := by
    rintro x y ⟨M,hm⟩ ⟨N,hn⟩
    refine ⟨M+N,?_⟩
    rw [show diagonal (x+y) = diagonal x + diagonal y from (diagonal_add x y).symm,add_mul,hm,hn,Matrix.map_add,mul_add]
    exact map_add _
  neg_mem' := by
    rintro x ⟨M,h⟩
    refine ⟨-M,?_⟩
    rw [show diagonal (-x) = -diagonal x from (diagonal_neg x).symm,neg_mul,h,Matrix.map_neg,mul_neg]
    exact map_neg _
  mul_mem' := by
    rintro x y ⟨M,hm⟩ ⟨N,hn⟩
    refine ⟨M*N,?_⟩
    rw [show diagonal (x*y) = diagonal x * diagonal y from (diagonal_mul_diagonal x y).symm,
      mul_assoc,hn,← mul_assoc,hm,mul_assoc,Matrix.map_mul]

lemma unitV (d : ℕ) : IsUnit (V d).det :=
  isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr (distinct d))

lemma integral {x : Row d} (h : x ∈ alg d) : ∃ z : ℤ, ∑ i, x i = (z:ℝ) := by
  obtain ⟨M,e⟩ := h
  refine ⟨M.trace,?_⟩
  have a := congrArg (fun X => trace (X * (V d)⁻¹)) e
  rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (unitV d),mul_one,trace_diagonal,
    trace_mul_comm,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (unitV d),one_mul] at a
  rw [a]
  simp [Matrix.trace]

end Ledger.Lift

end

