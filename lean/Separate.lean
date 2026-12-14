import Mathlib

/- Separated sums for the two flattenings. The middle index can
depend on each term of a sum or product. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
namespace Separate
noncomputable section
open Classical Finset

variable {K X Y U V I : Type} [Field K] {r s : ℕ}

/-- At most r separated products. This allows empty sums. -/
def SumOf (r : ℕ) (A : X → Y → K) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (_ : Fintype.card D ≤ r) (f : X → D → K) (g : Y → D → K),
    ∀ x y, A x y = ∑ d, f x d * g y d

lemma factor [Fintype Y] (A : Matrix X Y K) :
    ∃ (B : Matrix X (Fin A.rank) K) (C : Matrix (Fin A.rank) Y K), B * C = A := by
  let f := A.mulVecLin
  let e : LinearMap.range f ≃ₗ[K] (Fin A.rank → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_pi,Fintype.card_fin];rfl)
  let u := (LinearMap.range f).subtype.comp e.symm.toLinearMap
  let v := e.toLinearMap.comp f.rangeRestrict
  refine ⟨LinearMap.toMatrix' u,LinearMap.toMatrix' v,?_⟩
  have h : u.comp v = Matrix.toLin' A := by
    apply LinearMap.ext
    intro x
    simp [u,v,f]
  rw [← LinearMap.toMatrix'_comp,h,LinearMap.toMatrix'_toLin']

lemma of_matrix [Fintype Y] (A : Matrix X Y K) : SumOf A.rank (fun i j => A i j) := by
  obtain ⟨B,C,h⟩ := factor A
  refine ⟨Fin A.rank,inferInstance,by simp,fun i k => B i k,fun j k => C k j,fun i j => ?_⟩
  exact congrArg (fun M => M i j) h.symm

lemma unit (g : X → K) (f : Y → K) : SumOf 1 (fun i j => g i * f j) :=
  ⟨Unit,inferInstance,by simp,fun i _ => g i,fun j _ => f j,by simp⟩

lemma from_rows [Fintype X] (A : X → Y → K) :
    SumOf (Fintype.card X) A :=
  ⟨X,inferInstance,le_rfl,fun i k => if k = i then 1 else 0,fun j k => A k j,by simp⟩

lemma from_columns [Fintype Y] (A : X → Y → K) :
    SumOf (Fintype.card Y) A :=
  ⟨Y,inferInstance,le_rfl,fun i k => A i k,fun j k => if k = j then 1 else 0,by simp⟩

variable {A : X → Y → K}

lemma SumOf.mono (h : SumOf r A) (hr : r ≤ s) : SumOf s A := by
  obtain ⟨D,ht,hd,h⟩ := h
  exact ⟨D,ht,hd.trans hr,h⟩

lemma SumOf.zero (h : SumOf 0 A) : A = 0 := by
  obtain ⟨D,ht,hd,f,g,h⟩ := h
  have : IsEmpty D := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hd)
  funext i j
  simp [h]

lemma SumOf.pull (h : SumOf r A) (a : U → X) (b : V → Y) :
    SumOf r (fun i j => A (a i) (b j)) := by
  obtain ⟨D,ht,hd,f,g,h⟩ := h
  exact ⟨D,ht,hd,f ∘ a,g ∘ b,fun _ _ => h ..⟩

lemma SumOf.swap (h : SumOf r A) : SumOf r (fun y x => A x y) := by
  obtain ⟨D,ht,hd,f,g,h⟩ := h
  exact ⟨D,ht,hd,g,f,fun x y => (h _ _).trans (sum_congr rfl fun _ _ => mul_comm ..)⟩

lemma SumOf.neg (h : SumOf r A) : SumOf r (fun i j => -A i j) := by
  obtain ⟨D,ht,hd,f,g,h⟩ := h
  exact ⟨D,ht,hd,fun i k => - f i k,g,by simp [h]⟩

variable [Fintype I] {F : I → X → Y → K} {n : I → ℕ}

lemma total (hf : ∀ i, SumOf (n i) (F i)) :
    SumOf (∑ i, n i) (fun x y => ∑ i, F i x y) := by
  choose D ht hd f g h using hf
  refine ⟨Σ i, D i,inferInstance,?_, fun x k => f k.1 x k.2,fun y k => g k.1 y k.2,?_⟩
  · rw [Fintype.card_sigma]
    exact sum_le_sum fun i _ => hd i
  · intro x y
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => h i x y

lemma combine (hf : ∀ i, SumOf (n i) (F i)) :
    SumOf (∏ i, n i) (fun x y => ∏ i, F i x y) := by
  choose D ht hd f g h using hf
  refine ⟨(i : I) → D i,inferInstance,?_, fun x d => ∏ i, f i x (d i),
    fun y d => ∏ i, g i y (d i),?_⟩
  · rw [Fintype.card_pi]
    exact prod_le_prod fun i _ => hd i
  · intro x y
    simp_rw [h]
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun _ _ => prod_mul_distrib

lemma stack (hf : ∀ i, SumOf (n i) (F i)) :
    SumOf (∑ i, n i) (fun x (y : I × Y) => F y.1 x y.2) := by
  choose D ht hd f g h using hf
  refine ⟨Σ i, D i,inferInstance,?_,fun x k => f k.1 x k.2,
    fun y k => if k.1 = y.1 then g k.1 y.2 k.2 else 0,?_⟩
  · rw [Fintype.card_sigma]
    exact sum_le_sum fun i _ => hd i
  · intro x y
    rw [Fintype.sum_sigma,sum_eq_single_of_mem y.1 (mem_univ _)]
    · simpa using h y.1 x y.2
    intro i _ hi
    simp [hi]

lemma SumOf.plus {B : X → Y → K} (h : SumOf r A) (k : SumOf s B) :
    SumOf (r+s) (fun i j => A i j + B i j) := by
  obtain ⟨D,ht,hd,f,g,h⟩ := h
  obtain ⟨E,hu,he,u,v,k⟩ := k
  refine ⟨D ⊕ E,inferInstance,by rw [Fintype.card_sum];omega,
    fun x => Sum.elim (f x) (u x),fun y => Sum.elim (g y) (v y),?_⟩
  intro x y
  simp [Fintype.sum_sum_type,h,k]

lemma SumOf.scale (h : SumOf r A) (c : X → K) :
    SumOf r (fun x y => c x * A x y) := by
  obtain ⟨D,ht,hd,f,g,h⟩ := h
  refine ⟨D,ht,hd,fun x i => c x * f x i,g,?_⟩
  simp [h,mul_sum,mul_assoc]

end
end Separate
