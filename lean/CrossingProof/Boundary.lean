import CrossingProof.Ports

/- Chapter 8. §8.2. Boundary order is tested by the signed area identity on flows, following the rotation-system convention of OpenAI's Diagonal/Disk. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map

variable {V W : Type}

abbrev Plane := ℚ × ℚ

def wedge (a b : Plane) := a.1*b.2 - a.2*b.1

noncomputable def area : List Plane → ℚ
  | [] => 0
  | a :: t => area t + wedge a t.sum

def vertexArea (u : Dart V → Plane) (x : V) :=
  area [u (x,0),u (x,1),u (x,2),u (x,3)]

def totalArea (u : Dart V → Plane) := ∑ᶠ v, vertexArea u v

structure Flow {B : Type} [AddCommGroup B] (G : Map V) (l : List (Dart V))
    (u : Dart V → B) : Prop where
  sum : ∀ v, ∑ i, u (v,i) = 0
  neg : ∀ d, d ∉ l → u (G.flip d) = -u d

def Disk (G : Map V) (l : List (Dart V)) : Prop :=
  ∀ u : Dart V → Plane, G.Flow l u → totalArea u = area (l.map u)

theorem wedge_add (a b c : Plane) : wedge a (b+c) = wedge a b + wedge a c := by
  simp [wedge]; ring

theorem add_wedge (a b c : Plane) : wedge (a+b) c = wedge a c + wedge b c := by
  simp [wedge]; ring

theorem wedge_flip (a b : Plane) : wedge a b = -wedge b a := by
  unfold wedge; ring

@[simp] theorem area_cons (p : Plane) (l : List Plane) :
    area (p::l) = area l + wedge p l.sum := rfl

theorem area_append (l r : List Plane) :
    area (l++r) = area l + area r + wedge l.sum r.sum := by
  induction l with
  | nil => simp [area,wedge]
  | cons x l h =>
    rw [List.cons_append,area_cons,area_cons,h,List.sum_cons,List.sum_append,wedge_add,add_wedge]
    abel

theorem area_cons_closed (p : Plane) (t : List Plane) (h : p+t.sum = 0) :
    area (p::t) = area t := by
  rw [area_cons,eq_neg_of_add_eq_zero_right h]
  simp [wedge,mul_comm]

theorem area_insert (a b c : List Plane) {p q : Plane} (h : p = -q)
    (hc : (q::c).sum = 0) :
    area (a++p::b) + area (q::c) = area (a++c++b) := by
  have d : c.sum = p := (eq_neg_of_add_eq_zero_right hc).trans h.symm
  rw [area_cons_closed q c hc,area_append,area_cons,List.sum_cons,List.append_assoc,
    area_append,area_append,List.sum_append,d]
  abel

theorem totalArea_eq [Fintype V] (u : Dart V → Plane) :
    totalArea u = ∑ v, vertexArea u v := finsum_eq_sum_of_fintype _

theorem Flow.boundary_sum [Finite V] {G : Map V} {l : List (Dart V)} {u : Dart V → Plane}
    (h : G.Flow l u) (hl : l.Nodup) (hs : ∀ d ∈ l, G.flip d = d) : (l.map u).sum = 0 := by
  let _ := Fintype.ofFinite V
  let e := G.involutive.toPerm
  have a : (∑ d : Dart V, u d) = 0 := by
    rw [Fintype.sum_prod_type]
    simp [h.sum]
  have b : (∑ d, u (G.flip d)) = 0 := (Equiv.sum_comp e u).trans a
  have eq : (∑ d ∈ l.toFinset, (u d + u d)) = 0 := by
    have k : (∑ d, (u d + u (G.flip d))) = 0 := by rw [Finset.sum_add_distrib,a,b,add_zero]
    rw [← k]
    refine (Finset.sum_congr rfl (g:=fun d => u d + u (G.flip d)) ?_).trans
      (Finset.sum_subset (Finset.subset_univ _) ?_)
    · intro d hd
      rw [hs d (List.mem_toFinset.mp hd)]
    intro d _ hd
    rw [h.neg d (mt List.mem_toFinset.mpr hd),add_neg_cancel]
  rw [Finset.sum_add_distrib] at eq
  rw [← List.sum_toFinset _ hl]
  exact Prod.ext (add_self_eq_zero.mp (congrArg Prod.fst eq))
    (add_self_eq_zero.mp (congrArg Prod.snd eq))

end SumProductProof.Map

end

