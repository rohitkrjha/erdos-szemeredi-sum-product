import CrossingProof.ProfileTotals

/- Chapter 8. §8.7. Read off a profile from a multiset, with precisely those key and summary pairs that correctly describe a nonempty fiber. Uniqueness comes from the ordered support representation. -/
set_option autoImplicit false
set_option maxHeartbeats 1790000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)


variable (g : Multiset B.A.Row)
def actual : B.Profile where
  data :=
    letI := Fintype.ofFinite (B.A.Key × B.Job)
    Finset.univ.filter fun z => B.describes z.1 z.2 (B.A.group g z.1)
  unique := by
    rintro ⟨k,u⟩ a ⟨l,v⟩ b e
    change k = l at e
    subst l
    exact Prod.ext rfl (B.reports_unique (Finset.mem_filter.mp a).2.2.2
      (Finset.mem_filter.mp b).2.2.2)

lemma in_actual (k : B.A.Key) (j : B.Job) :
    (k,j) ∈ (B.actual g).data ↔ B.describes k j (B.A.group g k) := by
  simp [actual]

def selected : (B.actual g).Choices := fun i =>
  ⟨B.A.group g i.val.1,(B.in_actual g _ _).mp i.property⟩

lemma group_ext {g t : Multiset B.A.Row} (h : ∀ k, B.A.group g k = B.A.group t k) : g = t := by
  apply Multiset.ext.mpr
  intro r
  have e := congrArg (Multiset.count r) (h (B.A.key r))
  simpa [Soup.group,Multiset.count_filter] using e

lemma actual_gather (p : B.Profile) (v : p.Choices) : B.actual (p.gather v) = p := by
  apply Profile.ext
  ext ⟨k,j⟩
  rw [B.in_actual,p.membership v k j]

variable [s.Ample]
lemma ungroup {x : s.Input} (h : B.A.Valid x g) :
    (B.actual g).gather (B.selected g) = g := by
  apply B.group_ext
  intro k
  by_cases e : B.A.group g k = 0
  · rw [e]
    refine (B.actual g).missing (B.selected g) k ?_
    rintro ⟨i,rfl⟩
    exact (B.selected g i).property.1 e
  obtain ⟨j,d,_⟩ := B.summary_of (B.small.count x g h k)
  have a : (k,j) ∈ (B.actual g).data :=
    (B.in_actual g k j).mpr ⟨e,fun _ r => (Multiset.mem_filter.mp r).2,d⟩
  exact (B.actual g).recover (B.selected g) ⟨(k,j),a⟩

end SumProductProof.Second.Book

end

