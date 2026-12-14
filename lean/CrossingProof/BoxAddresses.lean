import CrossingProof.SeatFormat

/- Chapter 8. §8.5. The first bit of a box address is its threshold. Zero padding embeds all used coordinates injectively. Unused addresses receive total zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec

structure Sim {s : Scale} (A : Soup s) where
  data : A.BoundedData
  small : A.SmallB

variable {s : Scale}
def notesAmt (a : Notes s) (b : Box s) : ℤ :=
  ∑ j, postAt (a j).1 (a j).2.val b

namespace Sim
variable {A : Soup s} (S : Sim A)

def box (c : A.Coord) : Box s :=
  (A.threshold c,S.data.coord.patch (S.data.coord.intoFin S.data.coord_len) c)

lemma box_injective : Function.Injective S.box :=
  fun _ _ e => patch_injective _ (congrArg Prod.snd e)

variable {σ : Type} {u : σ → A.Coord → ℤ}

def notes (a : A.Postings u) (t : σ) : Notes s :=
  fun j => (S.box (a.dst j t),⟨a.amount j t,a.small j t⟩)
lemma notes_box (a : A.Postings u) (t : σ) (c : A.Coord) :
    notesAmt (S.notes a t) (S.box c) = u t c := by
  rw [a.spec t,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [notes,postAt,S.box_injective.eq_iff]
lemma notes_outside (a : A.Postings u) (t : σ) {b : Box s} (h : b ∉ Set.range S.box) :
    notesAmt (S.notes a t) b = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  exact ite_eq_right fun e => h ⟨a.dst j t,e.symm⟩

lemma easy_notes {w : ℕ} {T : Signals σ} (a : A.Postings u)
    (h : a.outputs S.data.coord ⊆ T) :
    (notesCodec s).Easy w T 0 (S.notes a) := by
  apply easy_pi_iff.mpr
  intro j
  have c : S.data.coord.Easy w T 0 (a.dst j) :=
    fun i => .input (h (Set.mem_iUnion.mpr ⟨j,.inl (.inl ⟨i,rfl⟩)⟩))
  have b : Bit w T 0 (fun t => A.threshold (a.dst j t)) :=
    .input (h (Set.mem_iUnion.mpr ⟨j,.inl (.inr rfl)⟩))
  refine easy_prod_iff.mpr ⟨(easy_bool_iff.mpr b).prod (c.patch _),?_⟩
  intro i
  exact .input (h (Set.mem_iUnion.mpr ⟨j,.inr ⟨i,rfl⟩⟩))

end Sim

end SumProductProof.Host

end

