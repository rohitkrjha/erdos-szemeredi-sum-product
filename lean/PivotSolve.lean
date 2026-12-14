import PivotChart
import VariableOrder

/- Recover arbitrary residuals by solving the pivot equations over Witt vectors.
Invertibility is checked on the zeroth slot over the rational function field. -/
set_option autoImplicit false
set_option maxHeartbeats 790000
namespace PivotSolve
noncomputable section

open Classical Finset MvPolynomial PivotChart WittTools
variable {ι H Q A B E K : Type} [CommRing A] [CommRing B]
variable (c : Chart ι H Q) {p s : ℕ}

def minor (v : ι → A) : Matrix Q Q A :=
  Matrix.of fun j k => entry c v (c.pivot (some j)) k

def aug (v : ι → A) : Matrix (Option Q) (Option Q) A :=
  Matrix.of fun j k => k.elim (v (c.row (c.pivot j))) (entry c v (c.pivot j))

def specialize (A : Type) [CommRing A] (i : ι) :=
  if i = key c then (1:A) else if i ∈ Set.range c.row then 0 else c.diag i

lemma minor_map (v : ι → A) (φ : A →+* B) :
    (minor c v).map φ = minor c (φ ∘ v) := by
  ext j k
  exact map_entry c _ _ _ _

lemma aug_map (v : ι → A) (φ : A →+* B) :
    (aug c v).map φ = aug c (φ ∘ v) := by
  ext j k
  cases k with
  | none => rfl
  | some k => exact map_entry c _ _ _ _

lemma entry_special (A : Type) [CommRing A] (j : Option Q) (k : Q) :
    entry c (specialize c A) (c.pivot j) k = if j = some k then 1 else 0 := by
  have he := c.unit j k
  unfold entry
  cases h : c.col (c.pivot j) k with
  | none =>
    rw [h] at he
    have hn : j ≠ some k := by intro e; simp [e] at he
    simp [hn]
  | some i =>
    rw [h] at he
    have hi : i ≠ key c := fun e => c.outside _ _ _ h ⟨_,e.symm⟩
    change c.diag i = _ at he
    simp [specialize,hi,he,c.outside _ _ _ h,apply_ite Nat.cast]

lemma aug_special (A : Type) [CommRing A] : aug c (specialize c A) = 1 := by
  ext j k
  rw [Matrix.one_apply]
  cases k with
  | none =>
    change specialize c A (c.row (c.pivot j)) = _
    cases j with
    | none => simp [specialize,key]
    | some j =>
      have he : c.row (c.pivot (some j)) ≠ key c := by
        intro h
        have := c.pivot.injective (c.row.injective h)
        contradiction
      simp [specialize,he]
  | some k => exact entry_special c A j k

lemma minor_special (A : Type) [CommRing A] : minor c (specialize c A) = 1 := by
  ext j k
  rw [Matrix.one_apply]
  simpa [minor] using entry_special c A (some j) k

variable [Fintype Q]
lemma solve_minor {v : ι → A} (hd : IsUnit (minor c v).det) :
    ∃ z : Q → A, ∀ j, linear c v z (c.pivot (some j)) = v (label c j) := by
  let M := minor c v
  let y := fun j => v (label c j)
  let z := (M⁻¹).mulVec y
  have he : M.mulVec z = y := by
    unfold z
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hd,Matrix.one_mulVec]
  exact ⟨z,congrFun he⟩

lemma aug_separate [Nontrivial A] {v : ι → A} {z : Q → A} (ha : IsUnit (aug c v).det)
    (hz : ∀ j, linear c v z (c.pivot (some j)) = v (label c j)) :
    v (key c) - linear c v z (c.pivot none) ≠ 0 := by
  intro he
  let w : Option Q → A := fun j => j.elim 1 (fun k => -z k)
  have hw : (aug c v).mulVec w = 0 := by
    funext j
    rw [Matrix.mulVec,dotProduct,Fintype.sum_option]
    change v (c.row (c.pivot j))*1 +
      ∑ k, entry c v (c.pivot j) k * (-z k) = 0
    simp only [mul_one,mul_neg,sum_neg_distrib,← sub_eq_add_neg]
    cases j with
    | none => exact he
    | some j => exact sub_eq_zero.mpr (hz j).symm
  have hw0 : w = 0 := by
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr ha)
    rw [hw,Matrix.mulVec_zero]
  exact one_ne_zero (congrFun hw0 none)

variable [Fact p.Prime] [Field E] [CharP E p]
lemma solve {v : ι → W p (s+1) E}
    (h₁ : (minor c (base p s E ∘ v)).det ≠ 0)
    (h₂ : (aug c (base p s E ∘ v)).det ≠ 0) :
    ∃ z : Q → W p (s+1) E,
      (∀ j, linear c v z (c.pivot (some j)) = v (label c j)) ∧
      IsUnit (v (key c) - linear c v z (c.pivot none)) := by
  have hd : IsUnit (minor c v).det := by
    apply unit_of_base
    rw [← base_apply,RingHom.map_det,RingHom.mapMatrix_apply,minor_map]
    exact isUnit_iff_ne_zero.mpr h₁
  obtain ⟨z,hz⟩ := solve_minor c hd
  refine ⟨z,hz,?_⟩
  apply unit_of_base
  rw [← base_apply,map_sub,map_linear,isUnit_iff_ne_zero]
  apply aug_separate c (z := base p s E ∘ z) (isUnit_iff_ne_zero.mpr h₂)
  intro j
  rw [← map_linear,hz]
  rfl

lemma repack (v : ι → A) (u : Q → A) (g : A) (y : H → A)
    (hy : y (c.pivot none) = 1) (h0 : ∀ j, y (c.pivot (some j)) = 0) :
    ∃ w, w (key c) = g ∧ simplify c w = fill c v u g y := by
  let t (k : Option Q) : A := k.elim g u
  let r := Function.extend c.pivot t y
  let w := edit c v r
  have hp (j : Option Q) : w (c.row (c.pivot j)) = t j := by
    rw [show w = edit c v r from rfl,inside]
    exact c.pivot.injective.extend_apply _ _ _
  have hk : w (key c) = g := hp none
  have hu : aux c w = u := funext fun j => hp (some j)
  have he : residual c w = y := by
    funext i
    unfold PivotChart.residual
    by_cases hi : i ∈ Set.range c.pivot
    · obtain ⟨j,rfl⟩ := hi
      cases j with
      | none => simp [hy]
      | some j =>
        have hn : c.pivot (some j) ≠ c.pivot none :=
          fun h => Option.some_ne_none _ (c.pivot.injective h)
        simp [hn,h0]
    have hn : i ≠ c.pivot none := fun h => hi ⟨_,h.symm⟩
    rw [ite_eq_right hn,ite_eq_right hi,show w = edit c v r from rfl,inside]
    exact Function.extend_apply' t y i hi
  refine ⟨w,hk,?_⟩
  rw [simplify,hu,hk,he]
  funext k
  by_cases h : k ∈ Set.range c.row
  · obtain ⟨i,rfl⟩ := h
    simp only [fill,inside,linear,w,stable]
  rw [fill,fill,untouched _ _ _ h,untouched _ _ _ h]
  exact untouched _ _ _ h

lemma restore (v : ι → A) (u : Q → A) (g : A) (z : Q → A)
    (hz : ∀ j, linear c v z (c.pivot (some j)) = v (label c j))
    (hd : IsUnit (v (key c) - linear c v z (c.pivot none))) :
    ∃ w, g ∣ w (key c) ∧ simplify c w = fill c v u g (v ∘ c.row) := by
  let d := v (key c) - linear c v z (c.pivot none)
  obtain ⟨a,ha⟩ := (isUnit_iff_dvd_one.mp hd)
  have ha' : d*a = 1 := ha.symm
  let r (i : H) := (v (c.row i) - linear c v z i) * a
  let t (j : Q) := u j + g * z j
  have hn (j : Q) : r (c.pivot (some j)) = 0 := by
    unfold r
    rw [hz]
    simp [label]
  obtain ⟨w,hw,he⟩ := repack c v t (g*d) r ha' hn
  refine ⟨w,⟨d,hw⟩,he.trans ?_⟩
  have hl (i : H) : linear c v t i = linear c v u i + g * linear c v z i := by
    unfold linear t
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  unfold fill
  apply congrArg (edit c v)
  funext i
  dsimp [r]
  rw [hl]
  linear_combination g * (v (c.row i) - linear c v z i) * ha'

omit [Fact p.Prime] [CharP E p] in
lemma generic [Field K] (x : ι → A) (u : A →+* E) (hu : Function.Injective u)
    (t : A →+* K) (ht : t ∘ x = specialize c K) :
    (minor c (u ∘ x)).det ≠ 0 ∧ (aug c (u ∘ x)).det ≠ 0 := by
  have h (M : Matrix Q Q A) : u M.det = 0 → t M.det = 0 :=
    fun e => by rw [hu (e.trans (map_zero _).symm),map_zero]
  have h₁ : u (minor c x).det ≠ 0 := by
    intro he
    have hh := h _ he
    rw [RingHom.map_det,RingHom.mapMatrix_apply,minor_map,ht,minor_special,
      Matrix.det_one] at hh
    exact one_ne_zero hh
  have h₂ : u (aug c x).det ≠ 0 := by
    intro he
    have hh : t (aug c x).det = 0 := by rw [hu (he.trans (map_zero _).symm),map_zero]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,aug_map,ht,aug_special,
      Matrix.det_one] at hh
    exact one_ne_zero hh
  rw [RingHom.map_det,RingHom.mapMatrix_apply,minor_map] at h₁
  rw [RingHom.map_det,RingHom.mapMatrix_apply,aug_map] at h₂
  exact ⟨h₁,h₂⟩
end
end PivotSolve
