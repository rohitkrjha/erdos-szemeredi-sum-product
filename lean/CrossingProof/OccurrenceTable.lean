import Mathlib

/- Chapter 8. §8.4. Tabulation of a finite family remembers multiplicity and forgets its indexing. We use the multiset representation of records from OpenAI's Diagonal. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace Multiset

open Function
variable {I J X Y : Type*}

def tab [Finite I] (f : I → X) : Multiset X :=
  let _ := Fintype.ofFinite I
  Finset.univ.val.map f

lemma tab_def [Fintype I] (f : I → X) : tab f = Finset.univ.val.map f := by
  unfold tab
  congr!

lemma tab_eq_sum [Fintype I] (f : I → X) : tab f = ∑ i, ({f i} : Multiset X) := by
  rw [tab_def,Finset.sum_eq_multiset_sum,← sum_map_singleton (Finset.univ.val.map f),map_map]
  rfl

lemma prod_tab [Fintype I] [CommMonoid X] (f : I → X) : (tab f).prod = ∏ i, f i := by
  rw [tab_def]; rfl
lemma sum_tab [Fintype I] [AddCommMonoid X] (f : I → X) : (tab f).sum = ∑ i, f i := by
  rw [tab_def]; rfl
lemma bind_tab [Fintype I] (f : I → X) (u : X → Multiset Y) :
    (tab f).bind u = ∑ i, u (f i) := by rw [tab_def,bind_map]; rfl

variable [Finite I] [Finite J]

@[simp] lemma map_tab (f : I → X) (g : X → Y) : (tab f).map g = tab (fun i => g (f i)) :=
  map_map ..
@[simp] lemma mem_tab {f : I → X} {x : X} : x ∈ tab f ↔ ∃ i, f i = x := by simp [tab]
@[simp] lemma card_tab (f : I → X) : card (tab f) = Nat.card I := by
  let _ := Fintype.ofFinite I
  simp [tab_def,Nat.card_eq_fintype_card]
lemma nodup_tab {f : I → X} : Nodup (tab f) ↔ Injective f := by
  let _ := Fintype.ofFinite I
  simp [tab_def,nodup_map_iff_inj_on Finset.univ.nodup,Injective]

lemma count_tab [DecidableEq X] (f : I → X) (x : X) :
    count x (tab f) = Nat.card {i // f i = x} := by
  let _ := Fintype.ofFinite I
  simp [tab_def, count_map, Nat.card_eq_fintype_card, Fintype.card_subtype, eq_comm (a:=x)]
  rfl
lemma filter_tab (p : X → Prop) [DecidablePred p] (f : I → X) :
    (tab f).filter p = tab (fun i : {i // p (f i)} => f i) := by
  let _ := Fintype.ofFinite I
  rw [tab_def,tab_def,filter_map]
  exact (Finset.univ_val_map_subtype_restrict f (p ∘ f)).symm

end Multiset

end

