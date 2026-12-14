import CrossingProof.KeyProfile

/- Chapter 8. §8.7. Gathering one choice for each selected key is reversible. Filtering by that key recovers the entire multiset of its chosen rows. -/
set_option autoImplicit false
set_option maxHeartbeats 1770000
noncomputable section
open Classical
namespace SumProductProof.Second.Book.Profile

variable {s : Scale} {B : Book s} (p : B.Profile)

variable (v : p.Choices)

lemma filtered (k : B.A.Key) :
    B.A.group (p.gather v) k = ∑ i, B.A.group (v i).val k := by
  let select : Multiset B.A.Row →+ Multiset B.A.Row :=
    { toFun := fun a => B.A.group a k
      map_zero' := rfl
      map_add' := Multiset.filter_add _ }
  exact map_sum select _ _

lemma absent (i : p.Used) (k : B.A.Key) (h : p.key i ≠ k) : B.A.group (v i).val k = 0 :=
  Multiset.filter_eq_nil.mpr (fun r e t => h (((v i).property.2.1 r e).symm.trans t))

lemma recover (i : p.Used) : B.A.group (p.gather v) (p.key i) = (v i).val := by
  rw [p.filtered,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact Multiset.filter_eq_self.mpr (v i).property.2.1
  exact fun j _ h => p.absent v j _ (fun e => h (p.distinct e))

lemma missing (k : B.A.Key) (e : k ∉ Set.range p.key) :
    B.A.group (p.gather v) k = 0 := by
  rw [p.filtered]
  exact Finset.sum_eq_zero (fun i _ => p.absent v i _ (fun a => e ⟨i,a⟩))

lemma membership (k : B.A.Key) (j : B.Job) :
    (k,j) ∈ p.data ↔ B.describes k j (B.A.group (p.gather v) k) := by
  constructor
  · intro e
    let i : p.Used := ⟨(k,j),e⟩
    have a := p.recover v i
    change B.A.group _ k = _ at a
    rw [a]
    exact (v i).property
  intro d
  by_cases a : k ∈ Set.range p.key
  · obtain ⟨i,rfl⟩ := a
    rw [p.recover] at d
    rw [B.reports_unique d.2.2 (v i).property.2.2]
    exact i.property
  exact (d.1 (p.missing v k a)).elim

end SumProductProof.Second.Book.Profile

end

