import CrossingProof.Contraction
import CrossingProof.CyclicValues

/- Chapter 8. §8.3. Index each directed edge by its position in the cyclic list at its source. The lists need not have constant length. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Minor

variable {I : Type} {s : Finset I}

structure Rows (s : Finset I) where
  l : I → List I
  nod : ∀ i, (l i).Nodup
  internal : ∀ i j, j ∈ l i → i ∈ s
  simple : ∀ i, i ∉ l i
  sym : ∀ i j, j ∈ l i → i ∈ l j

namespace Rows

variable (R : Rows s)

abbrev D := (i : I) × Fin (R.l i).length
abbrev tip (d : R.D) := (R.l d.1).get d.2
lemma listed (d : R.D) : R.tip d ∈ R.l d.1 := List.get_mem _ _
abbrev src (d : R.D) : s := ⟨d.1,R.internal _ _ (R.listed d)⟩

lemma unique {d e : R.D} (a : d.1 = e.1) (b : R.tip d = R.tip e) : d = e := by
  obtain ⟨i,x⟩ := d
  obtain ⟨j,y⟩ := e
  change i = j at a
  subst j
  exact congrArg (Sigma.mk i) ((R.nod i).injective_get b)

lemma tip_ne (d : R.D) : R.tip d ≠ d.1 :=
  fun h => R.simple _ (h ▸ R.listed d)

def rev (d : R.D) : R.D :=
  ⟨R.tip d,(List.mem_iff_get.mp (R.sym _ _ (R.listed d))).choose⟩

@[simp] lemma rev_src (d : R.D) : (R.rev d).1 = R.tip d := rfl
@[simp] lemma rev_tip (d : R.D) : R.tip (R.rev d) = d.1 :=
  (List.mem_iff_get.mp (R.sym _ _ (R.listed d))).choose_spec

lemma inv : Function.Involutive R.rev := fun d => R.unique (R.rev_tip d) (R.rev_tip _)

lemma rev_ne (d : R.D) : R.rev d ≠ d := fun e => R.tip_ne d (congrArg Sigma.fst e)

def rot (d : R.D) : R.D := ⟨d.1,finRotate _ d.2⟩
@[simp] lemma rot_src (d : R.D) : (R.rot d).1 = d.1 := rfl

lemma rot_ne (h : ∀ i ∈ s, 2 ≤ (R.l i).length) (d : R.D) : R.rot d ≠ d := by
  obtain ⟨i,x⟩ := d
  have a := h i (R.src ⟨i,x⟩).property
  intro e
  have inj : Function.Injective (fun y : Fin (R.l i).length => (⟨i,y⟩ : R.D)) := by
    intro u v eq
    exact eq_of_heq (Sigma.mk.inj eq).2
  have bad : finRotate _ x = x := inj e
  let _ : NeZero (R.l i).length := ⟨by omega⟩
  rw [finRotate_apply] at bad
  have eq : (1 : Fin (R.l i).length) = 0 := add_left_cancel (bad.trans (add_zero x).symm)
  have val : (1 : Fin (R.l i).length).val = 1 := by
    rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
  rw [eq] at val
  exact absurd val (by simp)

lemma face_ne (d : R.D) : (R.rot ∘ R.rev) d ≠ d :=
  fun e => R.tip_ne d (congrArg Sigma.fst e)

lemma face_twice (h : ∀ i ∈ s, 2 ≤ (R.l i).length) (d : R.D) :
    (R.rot ∘ R.rev) ((R.rot ∘ R.rev) d) ≠ d := by
  intro bad
  have t : R.tip (R.rot (R.rev d)) = d.1 := congrArg Sigma.fst bad
  exact R.rot_ne h (R.rev d) (R.unique rfl (t.trans (R.rev_tip d).symm))

end Rows

end SumProductProof.Map.Minor

end

