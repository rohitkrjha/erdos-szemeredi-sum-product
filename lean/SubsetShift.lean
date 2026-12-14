import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push

/- A short-step nilpotent group built from the squarefree monomials
of a set of coordinates.  It works over the integers without scaling
the generators or changing coordinates in positive characteristic. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace SubsetShift
noncomputable section
open Classical Finset

variable {ι R S : Type} [DecidableEq ι] [CommRing R] [CommRing S]

abbrev Coef (ι R : Type) := Finset ι → R

def push (u : ι → R) (z : Coef ι R) (I : Finset ι) : R :=
  ∑ J ∈ I.powerset, z J * ∏ i ∈ I \ J, u i

lemma push_plus (u : ι → R) (z w : Coef ι R) :
    push u (z+w) = push u z + push u w := by
  funext I
  simp [push, add_mul, sum_add_distrib]

lemma push_neg (u : ι → R) (z : Coef ι R) :
    push u (-z) = - push u z := by
  funext I
  simp [push, sum_neg_distrib]

@[simp] lemma push_zero (u : ι → R) :
    push u (0 : Coef ι R) = 0 := by
  funext I
  simp [push]

@[simp] lemma zero_push (z : Coef ι R) :
    push 0 z = z := by
  funext I
  rw [push,sum_eq_single I]
  · simp
  · intro J hJ h
    obtain ⟨i,hi⟩ := Finset.sdiff_nonempty.mpr
      (show ¬I ⊆ J from fun h' => h (Subset.antisymm (mem_powerset.mp hJ) h'))
    rw [prod_eq_zero hi (by simp),mul_zero]
  simp

lemma push_add (u v : ι → R) (z : Coef ι R) :
    push (u+v) z = push u (push v z) := by
  funext I
  rw [add_comm]
  simp only [push,Pi.add_apply,Finset.prod_add,mul_sum,sum_mul,Finset.sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.1 ∪ a.2,a.1⟩) (fun a _ => ⟨a.2,a.1 \ a.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨J,U⟩ h
    simp only [Finset.mem_sigma,mem_powerset] at *
    exact ⟨union_subset h.1 (Subset.trans h.2 sdiff_subset), subset_union_left⟩
  · rintro ⟨I',J⟩ h
    simp only [Finset.mem_sigma,mem_powerset] at *
    exact ⟨Subset.trans h.2 h.1, sdiff_subset_sdiff h.1 Subset.rfl⟩
  · rintro ⟨J,U⟩ h
    simp only [Finset.mem_sigma,mem_powerset] at h
    have h' : (J ∪ U) \ J = U := by
      ext i
      simp only [mem_sdiff,mem_union]
      have := fun hU : i ∈ U => mem_sdiff.mp (h.2 hU)
      tauto
    simp [h']
  · rintro ⟨I',J⟩ h
    simp only [Finset.mem_sigma,mem_powerset] at h
    simp [union_sdiff_of_subset h.2]
  · rintro ⟨J,U⟩ h
    simp only [Finset.mem_sigma,mem_powerset] at h
    have h' : (J ∪ U) \ J = U := by
      ext i
      simp only [mem_sdiff,mem_union]
      have := fun hU : i ∈ U => mem_sdiff.mp (h.2 hU)
      tauto
    have hi : I \ (J ∪ U) = (I \ J) \ U := by ext; simp; tauto
    simp only [h',hi,mul_assoc]

@[ext] structure G (ι R : Type) where
  x : ι → R
  z : Coef ι R

instance : One (G ι R) := ⟨⟨0,0⟩⟩
instance : Mul (G ι R) := ⟨fun g h => ⟨g.x+h.x, g.z + push g.x h.z⟩⟩
instance : Inv (G ι R) := ⟨fun g => ⟨-g.x, -push (-g.x) g.z⟩⟩

omit [DecidableEq ι] in
@[simp] lemma one_x : (1 : G ι R).x = 0 := rfl
omit [DecidableEq ι] in
@[simp] lemma one_z : (1 : G ι R).z = 0 := rfl
@[simp] lemma mul_x (g h : G ι R) : (g*h).x = g.x + h.x := rfl
@[simp] lemma mul_z (g h : G ι R) : (g*h).z = g.z + push g.x h.z := rfl
@[simp] lemma inv_x (g : G ι R) : (g⁻¹).x = -g.x := rfl
@[simp] lemma inv_z (g : G ι R) : (g⁻¹).z = - push (-g.x) g.z := rfl

instance : Group (G ι R) where
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  mul_assoc g h j := by
    apply G.ext
    · simp [add_assoc]
    · simp [push_add,push_plus,add_assoc]
  inv_mul_cancel g := by ext <;> simp

def map (f : R →+* S) : G ι R →* G ι S where
  toFun g := ⟨f ∘ g.x, f ∘ g.z⟩
  map_one' := by ext <;> simp
  map_mul' g h := by ext <;> simp [push,map_sum,map_prod]

def lin (u : ι → R) : G ι R := ⟨u,0⟩
def tr (z : Coef ι R) : G ι R := ⟨0,z⟩
def unit (I : Finset ι) (r : R) : Coef ι R := fun J => if J = I then r else 0
def unitX (i : ι) (r : R) : ι → R := fun j => if j = i then r else 0
def move : Option ι → R → G ι R
  | none, t => tr (unit ∅ t)
  | some i, t => lin (unitX i t)
def middle [Fintype ι] (r : R) : G ι R := tr (unit univ r)

@[simp] lemma tr_add (z w : Coef ι R) : tr z * tr w = tr (z+w) := by
  apply G.ext <;> simp [tr]

@[simp] lemma lin_add (u v : ι → R) : lin u * lin v = lin (u+v) := by
  apply G.ext <;> simp [lin]

lemma tr_lin (g : G ι R) : tr g.z * lin g.x = g := by
  apply G.ext <;> simp [tr,lin]

lemma lin_tr_lin (u : ι → R) (z : Coef ι R) :
    lin u * tr z * (lin u)⁻¹ = tr (push u z) := by
  apply G.ext <;> simp [lin,tr]

@[simp] lemma push_unit (u : ι → R) (I J : Finset ι) (r : R) :
    push u (unit I r) J = if I ⊆ J then r * ∏ i ∈ J \ I, u i else 0 := by
  simp [push,unit,ite_mul]

lemma raise_one (i : ι) (I : Finset ι) (hi : i ∉ I) (u t : R) :
    push (unitX i t) (unit I u) =
      unit I u + unit (insert i I) (u*t) := by
  funext J
  rw [push_unit,Pi.add_apply]
  by_cases e : J = I
  · subst J
    have h : I ≠ insert i I := fun e => hi (e.symm ▸ mem_insert_self i I)
    simp [unit,h]
  by_cases f : J = insert i I
  · subst J
    have h : insert i I \ I = {i} := by ext; simp; grind
    rw [ite_eq_left (subset_insert i I),h,prod_singleton]
    simp [unit,unitX,e]
  rw [show unit I u J = 0 by simp [unit,e],
    show unit (insert i I) (u*t) J = 0 by simp [unit,f],add_zero]
  split
  · rename_i h
    have : ∃ a ∈ J \ I, a ≠ i := by
      by_contra! bad
      have eq : J ⊆ insert i I := by
        intro a ha
        by_cases ha' : a ∈ I
        · exact mem_insert_of_mem ha'
        exact mem_insert.mpr (Or.inl (bad a (mem_sdiff.mpr ⟨ha,ha'⟩)))
      by_cases hi' : i ∈ J
      · exact f (Subset.antisymm eq (insert_subset hi' h))
      exact e (Subset.antisymm (fun a ha =>
        (mem_insert.mp (eq ha)).resolve_left (by rintro rfl; contradiction)) h)
    obtain ⟨a,ha,hai⟩ := this
    rw [prod_eq_zero ha (by simp [unitX,hai]),mul_zero]
  rfl

lemma bracket (i : ι) (I : Finset ι) (hi : i ∉ I) (u t : R) :
    move (some i) t * tr (unit I u) * (move (some i) t)⁻¹ * (tr (unit I u))⁻¹ =
      tr (unit (insert i I) (u*t)) := by
  rw [move,lin_tr_lin,raise_one i I hi,add_comm,← tr_add,mul_inv_cancel_right]

lemma move_add (i : Option ι) (t u : R) :
    move i t * move i u = move i (t+u) := by
  cases i with
  | none =>
    rw [move,move,move,tr_add]
    congr 1
    funext j
    simp [unit]; split <;> simp
  | some i =>
    rw [move,move,move,lin_add]
    congr 1
    funext j
    simp [unitX]; split <;> simp

@[simp] lemma move_zero (i : Option ι) : move i (0:R) = 1 := by
  cases i <;> ext <;> simp [move,tr,lin,unit,unitX]

lemma move_inv (i : Option ι) (t : R) : (move i t)⁻¹ = move i (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [move_add,add_neg_cancel,move_zero])

lemma middle_add [Fintype ι] (t u : R) :
    middle (ι:=ι) t * middle u = middle (t+u) := by
  rw [middle,middle,middle,tr_add]
  congr 1
  funext i
  simp [unit]; split <;> simp

lemma middle_comm [Fintype ι] (t : R) (g : G ι R) :
    middle t * g = g * middle t := by
  have h : push g.x (unit univ t) = unit univ t := by
    funext J
    rw [push_unit]
    by_cases e : J = univ
    · subst J; simp [unit]
    have hn : ¬ (univ : Finset ι) ⊆ J := fun h => e (Subset.antisymm (subset_univ _) h)
    simp [unit,hn,e]
  apply G.ext
  · simp [middle,tr]
  · simp only [mul_z,middle,tr,zero_push,h,add_comm]

lemma map_move (f : R →+* S) (i : Option ι) (t : R) :
    map f (move i t) = move i (f t) := by
  cases i <;> ext <;> simp [map,move,tr,lin,unit,unitX,apply_ite f]

lemma map_middle [Fintype ι] (f : R →+* S) (t : R) :
    map (ι:=ι) f (middle t) = middle (f t) := by
  ext <;> simp [map,middle,tr,unit,apply_ite f]

end
end SubsetShift
