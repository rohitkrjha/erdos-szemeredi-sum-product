import CrossingProof.ShortSpans

/- Chapter 8. §8.2. Maximality gives a signed representation over the integers. No finite ambient coefficient group is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

variable {A : Type} [AddCommGroup A]
open Finset

lemma signed_basis (S : Finset A) :
    ∃ U ⊆ S, AddDissociated (U : Set A) ∧ ∀ x ∈ S, ∃ L ⊆ U, ∃ R ⊆ U,
      x = (∑ y ∈ L, y) - ∑ y ∈ R, y := by
  obtain ⟨U,h⟩ := (S.powerset.filter (fun t : Finset A => AddDissociated (t : Set A))).exists_maximal
    ⟨∅,by simp⟩
  simp only [mem_filter,mem_powerset] at h
  refine ⟨U,h.1.1,h.1.2,fun x hx => ?_⟩
  by_cases e : x ∈ U
  · exact ⟨{x},singleton_subset_iff.mpr e,∅,empty_subset _,by simp⟩
  have k : ¬AddDissociated (↑(insert x U) : Set A) := fun a =>
    h.not_gt ⟨insert_subset_iff.mpr ⟨hx,h.1.1⟩,a⟩ (ssubset_insert e)
  obtain ⟨B,C,hb,hc,d,ne,eq⟩ := not_addDissociated_iff_exists_disjoint.mp k
  rw [coe_subset] at hb hc
  by_cases a : x ∈ B
  · have f := disjoint_left.mp d a
    refine ⟨C,(subset_insert_iff_of_notMem f).mp hc,B.erase x,(subset_insert_iff.mp hb),?_⟩
    apply eq_sub_iff_add_eq.mpr
    rw [← eq,add_comm]
    exact sum_erase_add _ _ a
  have b := (subset_insert_iff_of_notMem a).mp hb
  by_cases z : x ∈ C
  · refine ⟨B,b,C.erase x,subset_insert_iff.mp hc,?_⟩
    apply eq_sub_iff_add_eq.mpr
    rw [eq,add_comm]
    exact sum_erase_add _ _ z
  exact (ne (h.1.2 b ((subset_insert_iff_of_notMem z).mp hc) eq)).elim

lemma rewrite_subset {L U : Finset A} (h : L ⊆ U) :
    ∑ y ∈ L, y = ∑ y ∈ U, if y ∈ L then y else 0 := by
  rw [← sum_filter]
  congr 1
  ext y
  exact ⟨fun hy => mem_filter.mpr ⟨h hy,hy⟩,fun hy => (mem_filter.mp hy).2⟩

end SumProductProof.Patch

end

