import CrossingProof.SignedRows

/- Chapter 8. §8.5. Split the multiset sum according to the unique admissible pin and isolate the +1 term at the first pin. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

variable {s : Scale}

def Soup.atPin {A : Soup s} {x : s.Input} (m : A.Config x) : s.Pin :=
  ⟨(-A.exponent m.val).toNat, by have := m.property.lo; omega⟩

lemma Soup.atPin_iff {A : Soup s} {x : s.Input} (m : A.Config x) (i : s.Pin) :
    A.exponent m.val = -(i.val : ℤ) ↔ atPin m = i := by
  have := m.property.hi
  rw [Fin.ext_iff]
  change _ ↔ (-A.exponent m.val).toNat = i.val
  omega

lemma Soup.val_by_pin (A : Soup s) (x : s.Input) :
    A.val x = ∑ i : s.Pin, (2 : ℝ)^(-(i.val : ℤ)) * A.pinCounts x i.val := by
  let := Fintype.ofFinite (A.Config x)
  simp only [val, pinCounts, finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e := (atPin_iff m (atPin m)).mpr rfl
  simp only [atPin_iff, apply_ite (Int.cast (R := ℝ)), Int.cast_zero, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, term]
  rw [e]

lemma Host.val_eq_one_add (F : Host s) (A : Soup s) (x : s.Input)
    (h : ∀ i, F.pinCounts x i = (if i.val = 0 then 1 else 0) + A.pinCounts x i.val) :
    F.val x = 1 + A.val x := by
  rw [val, A.val_by_pin]
  simp only [h, Int.cast_add, mul_add, Finset.sum_add_distrib]
  congr 1
  have hz (i : s.Pin) : i.val = 0 ↔ i = 0 := ⟨fun z => Fin.ext z, by rintro rfl; rfl⟩
  simp [hz,mul_ite]

end SumProductProof

end

