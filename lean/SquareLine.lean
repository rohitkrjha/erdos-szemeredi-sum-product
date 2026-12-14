import BooleanRecurrence
import LevelRetractions

/- The Boolean recurrence gives a retraction of the square-zero
ring. For a general cap we replace each variable by a sum of
square-zero variables. -/
set_option autoImplicit false
set_option maxHeartbeats 1130000
namespace SquareLine
noncomputable section
open Classical Finset SignSwitch BooleanOperators BooleanPotential BooleanRecurrence
  MvPolynomial GradedRetraction EncodedTests ExponentDigits ExponentOperators
  LevelRetractions DistributionDegrees
open Finsupp (weight)

variable {I J K : Type} [DecidableEq I] [Fintype I] [Field K]
  {p d q : ℕ} {A : I → J → ℤ}

def thin (x : I →₀ ℕ) := ∀ i, x i ≤ 1
def read (T : Table A K d) (x : I →₀ ℕ) := if thin x then T.w x.support else 0

omit [DecidableEq I] [Fintype I] in
lemma length_eq {x : I →₀ ℕ} (h : thin x) : weight (ones I) x = x.support.card := by
  rw [degree_one,Finsupp.degree_apply]
  have hh : ∑ i ∈ x.support, x i = ∑ _i ∈ x.support, (1:ℕ) := by
    apply sum_congr rfl
    intro i hi
    exact le_antisymm (h i) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  rw [hh]
  simp

omit [Fintype I] in
lemma increment (x : I →₀ ℕ) (i : I) :
    thin (x + Finsupp.single i 1) ↔ thin x ∧ i ∉ x.support := by
  constructor
  · intro h
    refine ⟨fun j => le_trans (Nat.le_add_right _ _) (h j),?_⟩
    specialize h i
    simpa [Finsupp.mem_support_iff] using h
  rintro ⟨hx,hi⟩ j
  by_cases h : j = i
  · subst j
    simp [Finsupp.notMem_support_iff.mp hi]
  simpa [Finsupp.single_eq_of_ne h] using hx j

lemma read_next (T : Table A K d) (x : I →₀ ℕ) (i : I) :
    read T (x + Finsupp.single i 1) =
      if thin x then takeAt i T.w x.support else 0 := by
  have hs : (x + Finsupp.single i 1).support = insert i x.support := by
    ext j
    by_cases he : j = i
    · subst j; simp [Finsupp.mem_support_iff]
    simp [Finsupp.mem_support_iff,Finsupp.single_eq_of_ne he,he]
  rw [read,increment,hs,take_apply]
  by_cases hx : thin x <;> by_cases hi : i ∈ x.support <;> simp [hx,hi]

lemma evaluate (T : Table A K d) (x : I →₀ ℕ) (j : J)
    (h : weight (ones I) x < d) :
    op (read T) (Dilation.form (reduce K A) j * mon K x) = X j * op (read T) (mon K x) := by
  rw [Dilation.form,sum_mul,map_sum,on_mon,read]
  simp_rw [smul_mul_assoc,map_smul,← mon_step,on_mon,read_next]
  by_cases hx : thin x
  · rw [length_eq hx] at h
    simp only [ite_eq_left hx,← T.rule j _ h,down_at]
    apply sum_congr rfl
    intro i _
    simp [reduce,smul_eq_C_mul,zsmul_eq_mul]
  simp [hx]

theorem truncate (T : Table A K d) :
    Nonempty (Dilation.Line (reduce K A) d 2) := by
  refine ⟨⟨op (read T),?_,?_,?_,?_⟩⟩
  · rw [← mon_zero I K,on_mon,read,ite_eq_left (by intro i; simp),Finsupp.support_zero,T.start]
  · intro n f hf
    refine grading ?_ hf
    intro x
    unfold read
    split
    · rename_i hx
      rw [length_eq hx]
      exact T.degree _
    exact GradedRetraction.empty K _ _
  · intro j n f hf hn
    apply extend_layer hf
    intro x hx
    exact evaluate T x j (by rw [hx]; unfold ones at hn; omega)
  intro i f
  rw [monomials f,mul_sum,map_sum]
  apply sum_eq_zero
  intro x _
  have hh : ¬thin (x+Finsupp.single i 2) := by
    intro he
    have hh := he i
    simp at hh
  have hx : X i ^ 2 * mon K x = mon K (x+Finsupp.single i 2) := by
    unfold mon
    rw [monomial_add_single,mul_comm]
  rw [mul_smul_comm,map_smul,hx,on_mon,read,ite_eq_right hh,smul_zero]

theorem square [Fintype J] [Nonempty I] [CharP K p]
    (h : Design A) (hd : 100*d ≤ Fintype.card I) (hp : threshold A d < p) :
    Nonempty (Dilation.Line (reduce K A) d 2) := by
  obtain ⟨T⟩ := BooleanRecurrence.build (K:=K) h hd hp le_rfl
  exact truncate T

end
end SquareLine
