import BooleanOperators

/- The integral Laplacian on one-forms. We keep the identity
on the unused layers, so a single ordinary determinant applies
in every characteristic. -/
set_option autoImplicit false
set_option maxHeartbeats 1230000
namespace BooleanLaplacian
noncomputable section
open Classical Finset SignSwitch BooleanOperators

variable {I J M N : Type} [DecidableEq I] [Fintype I] [Fintype J]
  [AddCommGroup M] [AddCommGroup N]

abbrev Forms (I J M : Type) := J → Finset I → M

def contraction (A : I → J → ℤ) (y : Forms I J M) : Finset I → M :=
  ∑ j, up A j (y j)

def Cycles (A : I → J → ℤ) (d : ℕ) (y : Forms I J M) :=
  (∀ j, Only d (y j)) ∧ ∀ j k, down A j (y k) = down A k (y j)

def box (A : I → J → ℤ) (y : Forms I J M) (j : J) (s : Finset I) :=
  (∑ k, up A k (down A k (y j)) s) +
    ∑ k, ∑ i, A i j • A i k • dir s i • y k s

def operator (A : I → J → ℤ) (d : ℕ) (y : Forms I J M) : Forms I J M :=
  fun j s => if s.card = d then box A y j s else y j s

variable (A : I → J → ℤ) (d : ℕ)

lemma operator_map (y : Forms I J M) (φ : M →+ N) (j : J) (s : Finset I) :
    φ (operator A d y j s) = operator A d (fun l t => φ (y l t)) j s := by
  by_cases h : s.card = d
  · simp [operator,h,box,map_zsmul,up_map,down_map]
  simp [operator,h]

lemma add (y z : Forms I J M) : operator A d (y+z) = operator A d y + operator A d z := by
  funext j s
  by_cases h : s.card = d
  · simp only [operator,h,ite_true,box,Pi.add_apply,map_add,smul_add,sum_add_distrib]
    abel
  simp [operator,h]

omit [Fintype J] in
lemma toggle (i : I) (f g : Finset I → ℝ) :
    ∑ s, f s * addAt i g s = ∑ s, takeAt i f s * g s := by
  let a := fun s : Finset I => if i ∈ s then s.erase i else insert i s
  have h : Function.Involutive a := by
    intro s
    by_cases hi : i ∈ s <;> simp [a,hi]
  rw [← Equiv.sum_comp (h.toPerm _) (fun s => f s * addAt i g s)]
  apply sum_congr rfl
  intro s _
  change f (a s) * addAt i g (a s) = _
  by_cases hi : i ∈ s <;> simp [a,add_apply,take_apply,hi]

omit [Fintype J] in
lemma adjoint (j : J) (f g : Finset I → ℝ) :
    ∑ s, f s * up A j g s = ∑ s, down A j f s * g s := by
  simp only [up_at,down_at,zsmul_eq_mul,mul_sum,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [mul_assoc,mul_left_comm (f _) (A i j:ℝ)]
  rw [← mul_sum,← mul_sum,toggle]

lemma off (y : Forms I J M) (h : operator A d y = 0) (j : J) :
    Only d (y j) := by
  intro s hs
  have he := congrFun (congrFun h j) s
  simpa [operator,hs] using he

lemma supported {y : Forms I J M} (h : ∀ j, Only d (y j)) :
    Only (d+1) (contraction A y) := by
  intro s hs
  rw [contraction,Finset.sum_apply]
  exact sum_eq_zero fun j _ => BooleanOperators.raise A j (h j) s hs

lemma on_cycles {y : Forms I J M} (h : Cycles A d y) (j : J) :
    operator A d y j = down A j (contraction A y) := by
  funext s
  by_cases hs : s.card = d
  · rw [operator,ite_eq_left hs,box,contraction,map_sum,Finset.sum_apply,← sum_add_distrib]
    exact sum_congr rfl fun k _ => by rw [commutator,h.2 j k]
  rw [operator,ite_eq_right hs,h.1 j s hs,lower A j (supported A d h.1) s hs]

lemma preserves {y : Forms I J M} (h : Cycles A d y) : Cycles A d (operator A d y) := by
  constructor
  · intro j
    rw [on_cycles A d h]
    exact lower A j (supported A d h.1)
  intro j k
  rw [on_cycles A d h,on_cycles A d h,d_square]

omit [DecidableEq I] in
lemma evaluate (v : J → ℝ) (s : Finset I) :
    ∑ j, v j * (∑ k, ∑ i, A i j • A i k • dir s i • v k) =
       ∑ i, (dir s i:ℝ) * value A v i ^ 2 := by
  have he (j : J) :
      v j * (∑ k, ∑ i, A i j • A i k • dir s i • v k) =
        ∑ i, (dir s i:ℝ) * ((A i j:ℝ)*v j) * value A v i := by
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [value,mul_sum,mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [zsmul_eq_mul]
    ring
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul,← mul_sum,sq,← mul_assoc]
  rfl

lemma component (y : Forms I J ℝ) (j : J) :
    0 ≤ ∑ s, y j s * (∑ k, up A k (down A k (y j)) s) := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_nonneg
  intro k _
  rw [adjoint]
  exact sum_nonneg fun _ _ => mul_self_nonneg _

theorem kernel [Nonempty I] (hA : Design A) (hd : 100*d ≤ Fintype.card I)
    (y : Forms I J ℝ) (hy : operator A d y = 0) : y = 0 := by
  have hh (j : J) (s : Finset I) : y j s * box A y j s = 0 := by
    by_cases hs : s.card = d
    · have he := congrFun (congrFun hy j) s
      rw [operator,ite_eq_left hs] at he
      rw [he]
      exact mul_zero _
    rw [off A d y hy j s hs,zero_mul]
  have he : ∑ j, ∑ s, y j s * box A y j s = 0 := by simp [hh]
  simp only [box,mul_add,sum_add_distrib] at he
  conv_lhs at he => rhs; rw [sum_comm]
  let v := fun s j => y j s
  let G := fun s => ∑ i, (dir s i:ℝ) * value A (v s) i ^ 2
  have hG : ∑ s, G s ≤ 0 := by
    refine le_trans ?_ ((le_add_of_nonneg_left
      (sum_nonneg fun j _ => component A y j)).trans he.le)
    apply le_of_eq
    exact sum_congr rfl fun s _ => (evaluate A (v s) s).symm
  have hpos (s : Finset I) (hn : v s ≠ 0) : 0 < G s := by
    have hs : s.card = d := Classical.byContradiction fun h =>
      hn (funext fun j => off A d y hy j s h)
    exact definite hA _ hn _ (by rw [hs]; exact hd)
  have hn (s : Finset I) : 0 ≤ G s := by
    by_cases hs : v s = 0
    · simp [G,hs,value]
    exact (hpos s hs).le
  funext j s
  have hv : v s = 0 := Classical.byContradiction fun h =>
    (not_lt.mpr hG) (sum_pos' (fun t _ => hn t) ⟨s,mem_univ _,hpos s h⟩)
  exact congrFun hv j

end
end BooleanLaplacian
