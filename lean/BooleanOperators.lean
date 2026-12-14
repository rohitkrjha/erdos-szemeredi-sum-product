import SignSwitch
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.Abel

/- Creation and annihilation operators on subsets, and their
integer combinations. We work with arbitrary coefficient groups
to allow a change of scalars after fixing the operator. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace BooleanOperators
noncomputable section
open Classical Finset SignSwitch

variable {I J M N : Type} [DecidableEq I] [AddCommGroup M] [AddCommGroup N]

def takeAt (i : I) : (Finset I → M) →+ (Finset I → M) where
  toFun f s := if i ∈ s then 0 else f (insert i s)
  map_zero' := by ext; simp
  map_add' := by intro f g; funext s; simp; split <;> simp

def addAt (i : I) : (Finset I → M) →+ (Finset I → M) where
  toFun f s := if i ∈ s then f (s.erase i) else 0
  map_zero' := by ext; simp
  map_add' := by intro f g; funext s; simp; split <;> simp

lemma take_apply (i : I) (f : Finset I → M) (s : Finset I) :
    takeAt i f s = if i ∈ s then 0 else f (insert i s) := rfl

lemma add_apply (i : I) (f : Finset I → M) (s : Finset I) :
    addAt i f s = if i ∈ s then f (s.erase i) else 0 := rfl

lemma commute (i k : I) (f : Finset I → M) :
    takeAt i (takeAt k f) = takeAt k (takeAt i f) := by
  by_cases he : i = k
  · rw [he]
  funext s
  simp only [take_apply,mem_insert,he,Ne.symm he,false_or]
  split <;> split <;> simp [insert_comm]

lemma cross (i k : I) (f : Finset I → M) (s : Finset I) :
    takeAt i (addAt k f) s = addAt k (takeAt i f) s +
      if k = i then (dir s i) • f s else 0 := by
  by_cases he : k = i
  · subst k
    by_cases h : i ∈ s <;> simp [take_apply,add_apply,dir,h]
  by_cases hi : i ∈ s <;> by_cases hk : k ∈ s <;>
    simp [take_apply,add_apply,he,Ne.symm he,hi,hk,erase_insert_of_ne]

variable [Fintype I] (A : I → J → ℤ)

def down (j : J) : (Finset I → M) →+ (Finset I → M) := ∑ i, A i j • takeAt i
def up (j : J) : (Finset I → M) →+ (Finset I → M) := ∑ i, A i j • addAt i

lemma down_eq (j : J) (f : Finset I → M) : down A j f = ∑ i, A i j • takeAt i f := by
  simp [down]
lemma up_eq (j : J) (f : Finset I → M) : up A j f = ∑ i, A i j • addAt i f := by
  simp [up]

lemma down_at (j : J) (f : Finset I → M) (s : Finset I) :
    down A j f s = ∑ i, A i j • takeAt i f s := by simp [down_eq,Finset.sum_apply]
lemma up_at (j : J) (f : Finset I → M) (s : Finset I) :
    up A j f s = ∑ i, A i j • addAt i f s := by simp [up_eq,Finset.sum_apply]

lemma d_square (j k : J) (f : Finset I → M) :
    down A j (down A k f) = down A k (down A j f) := by
  simp only [down_eq,map_sum,map_zsmul,Finset.smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => by rw [commute,smul_comm]

lemma commutator (j k : J) (f : Finset I → M) (s : Finset I) :
    down A j (up A k f) s =
      up A k (down A j f) s + ∑ i, A i j • A i k • (dir s i) • f s := by
  rw [down_at,up_at,up_eq,down_eq]
  simp only [map_sum,map_zsmul,Finset.sum_apply,Pi.smul_apply,Finset.smul_sum]
  conv_rhs => lhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp_rw [cross,smul_add]
  rw [sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [sum_eq_single_of_mem i (mem_univ _),ite_eq_left rfl]
  intro a _ ha
  simp [ha]

lemma down_map (j : J) (f : Finset I → M) (s : Finset I) (φ : M →+ N) :
    φ (down A j f s) = down A j (fun t => φ (f t)) s := by
  rw [down_at,down_at,map_sum]
  exact sum_congr rfl fun i _ => by
    by_cases h : i ∈ s <;> simp [take_apply,h,map_zsmul]

lemma up_map (j : J) (f : Finset I → M) (s : Finset I) (φ : M →+ N) :
    φ (up A j f s) = up A j (fun t => φ (f t)) s := by
  rw [up_at,up_at,map_sum]
  exact sum_congr rfl fun i _ => by
    by_cases h : i ∈ s <;> simp [add_apply,h,map_zsmul]

def Only (d : ℕ) (f : Finset I → M) := ∀ s, s.card ≠ d → f s = 0

lemma lower {d : ℕ} {f : Finset I → M} (j : J) (h : Only (d+1) f) :
    Only d (down A j f) := by
  intro s hs
  rw [down_at]
  apply sum_eq_zero
  intro i _
  by_cases hi : i ∈ s
  · simp [take_apply,hi]
  rw [take_apply,ite_eq_right hi,h _ (by rw [card_insert_of_notMem hi]; omega),smul_zero]

lemma raise {d : ℕ} {f : Finset I → M} (j : J) (h : Only d f) :
    Only (d+1) (up A j f) := by
  intro s hs
  rw [up_at]
  apply sum_eq_zero
  intro i _
  by_cases hi : i ∈ s
  · have hc := card_erase_add_one hi
    rw [add_apply,ite_eq_left hi,h _ (by omega),smul_zero]
  simp [add_apply,hi]

end
end BooleanOperators
