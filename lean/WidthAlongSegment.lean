import WidthIncrements

/- Iteration of a width increment along a line of translations. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Nonempty I] {p q : Tariff E} {t : ℝ}
variable {A B D : Finset E} {a b c v : E}

def slide (A : Finset E) (v : E) := A.image fun a => a + v

lemma Isometric.slide_width (h : Isometric p) (ha : A.Nonempty) (v : E) :
    p.width (slide A v) = p.width A := by
  have e := h.translate id v
  rw [Tariff.pull_id] at e
  rw [slide,← p.pull_width _ _ ha]
  exact congrArg (fun q : Tariff E => q.width A) e

lemma Isometric.chain (h : Isometric p) (k : Increment p) (ha : a ∈ A) (v : E) (n : ℕ) :
    ∃ D, A ⊆ D ∧ a + (n:ℝ) • v ∈ D ∧
      p.width D ≤ p.width A + n*(p.width (A ∪ slide A v) - p.width A) := by
  have b : A.Nonempty := ⟨a,ha⟩
  induction n with
  | zero => exact ⟨A,Finset.Subset.refl _,by simpa using ha,by simp⟩
  | succ n ih =>
    obtain ⟨D,s,i,u⟩ := ih
    have g : slide A v ⊆ slide D v := Finset.image_mono (fun a => a+v) s
    have t := k.union (I:=slide A v) (b.image (fun a => a+v)) (A:=A ∪ slide A v) Finset.subset_union_right g
    rw [h.slide_width b,h.slide_width (b.mono s)] at t
    refine ⟨(A ∪ slide A v) ∪ slide D v,Finset.Subset.trans Finset.subset_union_left
      Finset.subset_union_left,Finset.mem_union_right _ ?_,?_⟩
    · refine Finset.mem_image.mpr ⟨_,i,?_⟩
      rw [Nat.cast_succ,add_smul,one_smul,add_assoc]
    rw [Nat.cast_succ]
    linarith only [t,u]

lemma Isometric.add_segment (h : Isometric p) (k : Increment p) (ha : A.Nonempty) (v : E) :
    p.width A + ‖v‖ ≤ p.width (A ∪ slide A v) := by
  obtain ⟨a,ha⟩ := ha
  apply le_sub_iff_add_le'.mp
  apply Tariff.slope (c:=p.width A)
  intro n
  obtain ⟨D,s,i,u⟩ := h.chain k ha v n
  have e : p.gap (a + (n:ℝ) • v) a ≤ p.width D :=
    p.width_mono (Finset.insert_nonempty ..) (Finset.insert_subset i (Finset.singleton_subset_iff.mpr (s ha)))
  rw [h,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,Nat.abs_cast] at e
  exact (e.trans u).trans_eq (add_comm ..)


end
end Ledger
