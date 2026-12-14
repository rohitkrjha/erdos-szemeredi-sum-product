import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith

/- Match a bijective translation on a finite box to an actual
permutation. All estimates below are in cardinalities. -/
set_option autoImplicit false
set_option maxHeartbeats 590000
namespace IntegerMasks
noncomputable section
open Classical Finset

variable {α : Type} [Fintype α] [DecidableEq α] {d e : α → ℕ}
def edge (n : ℕ) := Ico (0:ℤ) (n:ℤ)
def box (d : α → ℕ) := Fintype.piFinset fun i => edge (d i)

lemma mem {x : α → ℤ} : x ∈ box d ↔ ∀ i, 0 ≤ x i ∧ x i < (d i:ℤ) := by
  simp [box,Fintype.mem_piFinset,edge]

lemma size : #(box d) = ∏ i, d i := by
  simp [box,Fintype.card_piFinset,edge,Int.card_Ico]

def slab (d : α → ℕ) (i : α) (s : Finset ℤ) :=
  Fintype.piFinset (Function.update (fun j => edge (d j)) i s)

lemma slab_mem {x : α → ℤ} (hx : x ∈ box d) (i : α) {s : Finset ℤ} (h : x i ∈ s) :
    x ∈ slab d i s := by
  rw [slab,Fintype.mem_piFinset]
  rw [box,Fintype.mem_piFinset] at hx
  intro j
  by_cases e : j = i
  · subst j; simpa
  · rw [Function.update_of_ne e]; exact hx _

lemma slab_size (i : α) (s : Finset ℤ) :
    #(slab d i s) = #s * ∏ j ∈ univ.erase i, d j := by
  rw [slab,Fintype.card_piFinset,← mul_prod_erase _ _ (mem_univ i),Function.update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp [edge,Int.card_Ico]

def strip (d e : α → ℕ) (i : α) :=
  slab d i (edge (e i)) ∪ slab d i (Ico ((d i:ℤ) - e i) (d i:ℤ))

def margin (d e : α → ℕ) := univ.biUnion (strip d e)

lemma interior {x y : α → ℤ} (hx : x ∈ box d) (ho : x ∉ margin d e)
    (hb : ∀ i, (y i-x i).natAbs ≤ e i) : y ∈ box d := by
  rw [mem]
  intro i
  have he : x ∉ strip d e i := fun h => ho (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
  have h1 : x i ∉ edge (e i) := fun h => he (mem_union.mpr (Or.inl (slab_mem hx i h)))
  have h2 : x i ∉ Ico ((d i:ℤ) - e i) (d i:ℤ) :=
    fun h => he (mem_union.mpr (Or.inr (slab_mem hx i h)))
  rw [edge,mem_Ico] at h1
  rw [mem_Ico] at h2
  have h3 := mem.mp hx i
  have h4 := hb i
  omega

lemma margin_size {a b : ℕ} (hb : ∀ i, e i * b ≤ a * d i) :
    #(margin d e) * b ≤ Fintype.card α * (2 * a * #(box d)) := by
  refine (Nat.mul_le_mul_right b card_biUnion_le).trans ?_
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _ (2*a * #(box d)) (fun i _ => ?_)).trans (by simp)
  refine (Nat.mul_le_mul_right b (card_union_le _ _)).trans ?_
  rw [slab_size,slab_size,size,edge,Int.card_Ico,Int.card_Ico]
  simp only [sub_zero,sub_sub_cancel,Int.toNat_natCast]
  rw [← mul_prod_erase _ d (mem_univ i)]
  generalize (∏ j ∈ univ.erase i, d j) = t
  nlinarith [Nat.mul_le_mul_right t (hb i)]

lemma extend {δ : Type} [Fintype δ] (ok : δ → Prop) (f : Subtype ok → δ)
    (hi : Function.Injective f) : ∃ σ : Equiv.Perm δ, ∀ a ha, σ a = f ⟨a,ha⟩ := by
  let eq : Subtype ok ≃ {x // x ∈ Set.range f} := Equiv.ofInjective f hi
  exact ⟨eq.extendSubtype, fun x h => eq.extendSubtype_apply_of_mem x h⟩

theorem translate {a b : ℕ} (hb : ∀ i, e i * b ≤ a * d i)
    (f : (α → ℤ) → α → ℤ) (hi : Function.Injective f)
    (h : ∀ x ∈ box d, ∀ i, (f x i-x i).natAbs ≤ e i) :
    ∃ σ : Equiv.Perm ↥(box d),
      #{x : ↥(box d) | (σ x).val ≠ f x.val} * b ≤
        Fintype.card α * (2 * a * #(box d)) := by
  let ok : ↥(box d) → Prop := fun x => x.val ∉ margin d e
  let t : Subtype ok → ↥(box d) := fun x =>
    ⟨f x.val.val, interior x.val.property x.property (h x.val.val x.val.property)⟩
  have ht : Function.Injective t := by
    intro x y he
    exact Subtype.ext (Subtype.ext (hi (congrArg Subtype.val he)))
  obtain ⟨σ,hσ⟩ := extend ok t ht
  refine ⟨σ,(Nat.mul_le_mul_right b ?_).trans (margin_size hb)⟩
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro x hx
  rw [mem_coe,mem_filter] at hx
  by_contra hn
  exact hx.2 (congrArg Subtype.val (hσ x hn))

end
end IntegerMasks
