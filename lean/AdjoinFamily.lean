import OneMoreSite

/- Adjoin a family of midpoints simultaneously and preserve all old prices. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Tariff
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
variable {S R T : Type} {ι : Type*} {F : Filter ι} {q : ι → Tariff S} {p : Tariff S}

open Sum
variable {I : Type}

lemma finite_mids (p : Tariff S) (u v : I → S) (D : Finset I) :
    ∃ r : Tariff (S ⊕ I), r.pull inl = p ∧
      ∀ i ∈ D, r.Mid (inl (u i)) (inl (v i)) (inr i) := by
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨p.pull (Sum.elim id u),?_,by simp⟩
    rw [pull_twice,show Sum.elim id u ∘ inl = id from rfl,pull_id]
  | @insert i D hi ih =>
    obtain ⟨r,k,t⟩ := ih
    obtain ⟨w,e,h⟩ := r.extend_mid (inl (u i)) (inl (v i))
    let f : S ⊕ I → Option (S ⊕ I) := Sum.elim (some ∘ inl)
      (fun j => if j = i then none else some (inr j))
    refine ⟨w.pull f,?_,fun j hj => ?_⟩
    · rw [pull_twice,show f ∘ inl = some ∘ inl from rfl,← pull_twice,e,k]
    apply Mid.pull
    rcases Finset.mem_insert.mp hj with hji|hp
    · subst j
      rw [show f (inr i) = none by simp [f]]
      exact h
    have kji := ne_of_mem_of_not_mem hp hi
    rw [show f (inr j) = some (inr j) by simp [f,kji]]
    exact (t _ hp).image e

theorem many_mids [Nonempty S] (p : Tariff S) (u v : I → S) :
    ∃ r : Tariff (S ⊕ I), r.pull inl = p ∧
      ∀ i, r.Mid (inl (u i)) (inl (v i)) (inr i) := by
  choose r e t using p.finite_mids u v
  have k (D : Finset I) (x y : S) : (r D).gap (inl x) (inl y) = p.gap x y := by
    rw [← pull_gap,e]
  have h : Limited r atTop := by
    let x := Classical.arbitrary S
    apply Limited.basepoint (inl x)
    rintro (y|i)
    · exact ⟨p.gap x y,Eventually.of_forall fun D => (k D x y).le⟩
    refine ⟨p.gap x (u i) + p.gap (u i) (v i)/2,?_⟩
    filter_upwards [eventually_ge_atTop ({i} : Finset I)] with D hd
    apply ((r D).gap_triangle _ (inl (u i)) _).trans_eq
    rw [(t D i (hd (by simp))).1,k,k]
  obtain ⟨F,hne,hf,w,hw⟩ := h.select
  refine ⟨w,hw.preserves (fun A => Eventually.of_forall fun D => by rw [e]),
    fun i => hw.mid ?_⟩
  filter_upwards [(eventually_ge_atTop ({i} : Finset I)).filter_mono hf] with D hd
  exact t D i (hd (by simp))

end
end Ledger.Tariff
