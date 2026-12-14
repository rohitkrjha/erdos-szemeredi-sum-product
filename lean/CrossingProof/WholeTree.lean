import CrossingProof.GrowRegion

/- Chapter 8. §8.3. The maximal region in a connected graph covers the graph. The argument also handles the empty vertex type. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Route

variable {V : Type} {G : Map V}

open Finset

lemma whole [Fintype V] (conn : G.Preconn) : ∃ l A, Region G univ l A := by
  cases isEmpty_or_nonempty V with
  | inl e =>
    rw [univ_eq_empty]
    exact ⟨_,_,empty G⟩
  | inr e =>
    let v := Classical.choice e
    let avail := univ.filter fun s => v ∈ s ∧ ∃ l A, Region G s l A
    have some : avail.Nonempty := ⟨{v},mem_filter.mpr
      ⟨mem_univ _,mem_singleton_self _,_,_,start G v⟩⟩
    obtain ⟨s,hs,maximal⟩ := avail.exists_max_image Finset.card some
    obtain ⟨vs,l,A,ok⟩ := (mem_filter.mp hs).2
    have full : s = univ := by
      apply eq_univ_of_forall
      intro w
      refine (conn v w).induct (P := (· ∈ s)) vs ?_
      intro x i a
      let d := (x,i)
      let b := G.flip d
      by_contra out
      obtain ⟨r,hr⟩ := ok.first d a out
      have other : (G.flip b).1 ∉ ({b.1} : Finset V) := by
        rw [show G.flip b = d from G.involutive d,mem_singleton]
        intro eq
        exact out (eq ▸ (show d.1 ∈ s from a))
      obtain ⟨t,ht⟩ := (start G b.1).first b (mem_singleton_self _) other
      have h := maximal (insert b.1 s) (mem_filter.mpr
        ⟨mem_univ _,mem_insert_of_mem vs,_,_,hr.grow ht rfl out⟩)
      rw [card_insert_of_notMem out] at h
      omega
    exact ⟨l,A,full ▸ ok⟩

end SumProductProof.Map.Route

end

