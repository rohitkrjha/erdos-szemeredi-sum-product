import SignedWeights

/- Disjoint blocks of variables. Partial weights and coefficients
are taken in the ordinary monomial basis. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
namespace BlockPolynomials
noncomputable section
open Classical Finset MvPolynomial SignedWeights
open Finsupp (weight)

variable {J α β K : Type} [Fintype J] [Fintype α] [Fintype β] [Field K]

def merge (x : J → α →₀ ℕ) : (J × α) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => x i.1 i.2)
def part (x : (J × α) →₀ ℕ) (j : J) : α →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun a => x (j,a))
def localWeight (j : J) (w : α → ℤ) := fun i : J × α => if i.1 = j then w i.2 else 0
def totalWeight (J : Type) (w : α → ℤ) := fun i : J × α => w i.2
def place (K : Type) [Field K] (j : J) :=
  (rename (R:=K) (Prod.mk j : α → J × α))
def combine (f : J → MvPolynomial α K) := ∏ j, place K j (f j)

lemma merge_part (x : (J × α) →₀ ℕ) : merge (part x) = x := by ext i; rfl
lemma part_merge (x : J → α →₀ ℕ) : part (merge x) = x := by funext i; ext a; rfl

lemma weight_formula (x : α →₀ ℕ) (w : α → ℤ) :
    weight w x = ∑ i, x i • w i := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]

lemma one_weight (x : (J × α) →₀ ℕ) (j : J) (w : α → ℤ) :
    weight (localWeight j w) x = weight w (part x j) := by
  simp only [localWeight,weight_formula,
    Fintype.sum_prod_type]
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · simp; rfl
  intro i _ hi
  simp [hi]

lemma all_weights (x : (J × α) →₀ ℕ) (w : α → ℤ) :
    weight (totalWeight J w) x = ∑ j, weight w (part x j) := by
  simp only [totalWeight,weight_formula,
    Fintype.sum_prod_type]
  rfl

lemma merge_injective : Function.Injective (merge (J:=J) (α:=α)) :=
  Function.LeftInverse.injective part_merge

lemma sum_index (x : J → α →₀ ℕ) :
    ∑ j, Finsupp.mapDomain (Prod.mk j) (x j) = merge x := by
  ext ⟨i,a⟩
  rw [Finsupp.finsetSum_apply,sum_eq_single_of_mem i (mem_univ _)]
  · exact Finsupp.mapDomain_apply_of_injective (Prod.mk_right_injective i) (x i) a
  intro j _ hj
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨u,he⟩
  exact hj (congrArg Prod.fst he)

omit [Fintype α] [Fintype J] in
lemma prod_atom (s : Finset J) (x : J → α →₀ ℕ) (c : J → K) :
    ∏ i ∈ s, monomial (x i) (c i) = monomial (∑ i ∈ s, x i) (∏ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,ih,sum_insert hi,prod_insert hi,monomial_mul_monomial]

lemma collected (x : J → α →₀ ℕ) (c : J → K) :
    combine (fun j => monomial (x j) (c j)) = monomial (merge x) (∏ i, c i) := by
  simp only [combine,place,rename_monomial]
  rw [prod_atom,sum_index]

lemma assembled (f : J → MvPolynomial α K) :
    combine f = ∑ x ∈ Fintype.piFinset (fun j => (f j).support),
      monomial (merge x) (∏ j, (f j).coeff (x j)) := by
  have he (j : J) : place K j (f j) =
      ∑ x ∈ (f j).support, place K j (monomial x ((f j).coeff x)) := by
    rw [← map_sum,support_sum_monomial_coeff]
  unfold combine
  simp_rw [he]
  rw [Finset.prod_univ_sum]
  exact sum_congr rfl fun x _ => collected x (fun j => (f j).coeff (x j))

lemma combine_coeff (f : J → MvPolynomial α K) (y : J → α →₀ ℕ) :
    (combine f).coeff (merge y) = ∏ j, (f j).coeff (y j) := by
  rw [assembled,coeff_sum,sum_eq_single y]
  · rw [coeff_monomial,ite_eq_left rfl]
  · intro x _ hxy
    rw [coeff_monomial,ite_eq_right (fun h => hxy (merge_injective h))]
  intro hy
  rw [Fintype.mem_piFinset] at hy
  push Not at hy
  obtain ⟨j,hj⟩ := hy
  rw [prod_eq_zero (mem_univ j) (notMem_support_iff.mp hj),map_zero]; rfl

variable {V : Finset (α →₀ ℕ)}

def index (v : J → ↥V) := merge fun j => (v j).val

lemma index_injective : Function.Injective (index (J:=J) (V:=V)) := by
  intro x y h
  have hh := merge_injective h
  exact _root_.funext fun i => Subtype.ext (congrFun hh i)

def Shaped (V : Finset (α →₀ ℕ)) (f : MvPolynomial (J × α) K) :=
  ∀ x ∈ f.support, ∀ j, part x j ∈ V

lemma series {f : MvPolynomial (J × α) K} (h : Shaped V f) :
    f = ∑ v : J → ↥V, monomial (index v) (f.coeff (index v)) := by
  ext x
  rw [coeff_sum]
  by_cases hx : x ∈ f.support
  · let v : J → ↥V := fun i => ⟨part x i,h x hx i⟩
    have hv : index v = x := merge_part _
    rw [sum_eq_single_of_mem v (mem_univ _),coeff_monomial,ite_eq_left hv,hv]
    intro y _ hy
    exact (coeff_monomial ..).trans (ite_eq_right fun ht => hy (index_injective (ht.trans hv.symm)))
  rw [notMem_support_iff.mp hx]
  symm
  apply sum_eq_zero
  intro v _
  rw [coeff_monomial]
  split
  · rename_i he
    rw [he,notMem_support_iff.mp hx]
  rfl

end
end BlockPolynomials
