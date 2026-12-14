import SegmentHalving

/- A family of approximate geodesics on a single fixed enlarged set of sites. -/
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

abbrev mark (S : Type) (i : I) (t : ℝ) : S ⊕ (I × ℝ) := inr (i,t)

lemma grids [Nonempty S] (p : Tariff S) (u v : I → S) (n : ℕ) :
    ∃ r : Tariff (S ⊕ (I × ℝ)), r.pull inl = p ∧
      ∀ i, Track r (inl (u i)) (inl (v i)) (mark S i) ((1/2)^n) := by
  induction n with
  | zero =>
    let f : S ⊕ I × ℝ → S := Sum.elim id (u ∘ Prod.fst)
    refine ⟨p.pull f,?_,fun i => ?_⟩
    · rw [pull_twice,show f ∘ inl = id from rfl,pull_id]
    rw [pow_zero]
    exact Track.pull (Track.start p (u i) (v i))
  | succ n ih =>
    obtain ⟨r,hr,h⟩ := ih
    let L (w : I × ℝ) := if w.2 ≤ 1/2 then inl (u w.1) else mark S w.1 (2*w.2-1)
    let R (w : I × ℝ) := if w.2 ≤ 1/2 then mark S w.1 (2*w.2) else inl (v w.1)
    obtain ⟨t,ht,k⟩ := r.many_mids L R
    let j : S ⊕ I × ℝ → (S ⊕ I × ℝ) ⊕ I × ℝ := Sum.elim (inl ∘ inl) inr
    refine ⟨t.pull j,?_,fun i => ?_⟩
    · rw [pull_twice,show j ∘ inl = inl ∘ inl from rfl,← pull_twice,ht,hr]
    rw [pow_succ,← div_eq_mul_one_div]
    apply Track.pull
    change Track t (inl (inl (u i))) (inl (inl (v i))) (fun z => inr (i,z)) _
    refine ((h i).map ht).halve (fun z hz => ?_) (fun z hz => ?_)
    · simpa only [L,R,hz,ite_true,Function.comp_apply] using k (i,z)
    simpa only [L,R,not_le.mpr hz,ite_false,Function.comp_apply] using k (i,z)

end
end Ledger.Tariff
