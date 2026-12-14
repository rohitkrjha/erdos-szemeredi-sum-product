import PriceWindow

/- Uniform price control for every relabeling of a fixed support into a finite set. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S I J : Type} {p q : Tariff S} {V : Tariff S → Prop}
    {ε δ : ℝ}

lemma around_cost (p : Tariff S) (D : Finset S) (hd : D.Nonempty) (W : Pack I) (he : 0 < ε) :
    ∀ᶠ q in around p, ∀ f : I → S, (∀ i ∈ W.rangeSet, f i ∈ D) →
      (q.pull f).cost W ≤ (p.pull f).cost W + ε := by
  let a : ↥D := ⟨_,hd.choose_spec⟩
  let lift := fun (v : ↥W.rangeSet → ↥D) (i : I) =>
    (if h : i ∈ W.rangeSet then v ⟨i,h⟩ else a).val
  have h : ∀ᶠ q in around p, ∀ v, (q.pull (lift v)).cost W ≤ (p.pull (lift v)).cost W + ε := by
    apply eventually_all.mpr
    intro v
    exact ((((approaching p).pull (lift v)).cost W).eventually
      (ge_mem_nhds (lt_add_of_pos_right _ he)))
  filter_upwards [h] with q hq
  intro f g
  let v := fun i : ↥W.rangeSet => (⟨f i,g _ i.property⟩ : ↥D)
  have u (s : Tariff S) : (s.pull f).cost W = (s.pull (lift v)).cost W := by
    apply Tariff.pull_same
    intro i hi
    simp [lift,v,hi]
  rw [u p,u q]
  exact hq v

lemma around_gap (p : Tariff S) (D : Finset S) (he : 0 < ε) :
    ∀ᶠ q in around p, ∀ x ∈ D, ∀ y ∈ D, |q.gap x y - p.gap x y| ≤ ε := by
  refine (eventually_all_finset _).mpr fun x _ => (eventually_all_finset _).mpr fun y _ => ?_
  filter_upwards [Metric.tendsto_nhds.mp ((approaching p).gap x y) ε he] with q hq
  rw [Real.dist_eq] at hq
  exact hq.le

lemma around_width (p : Tariff S) (D : Finset S) (he : 0 < ε) :
    ∀ᶠ q in around p, q.width D ≤ p.width D + ε :=
  ((approaching p).width D).eventually (ge_mem_nhds (lt_add_of_pos_right _ he))


end
end Ledger
