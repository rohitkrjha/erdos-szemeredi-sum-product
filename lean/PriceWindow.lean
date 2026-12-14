import CompactPlane

/- Finite families of open price conditions, on a possibly infinite set of sites. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S I J : Type} {p q : Tariff S} {V : Tariff S → Prop}
    {ε δ : ℝ}

def Window (p : Tariff S) (D : Finset (Menu S)) (δ : ℝ) (q : Tariff S) :=
  ∀ A ∈ D, |q A - p A| ≤ δ

def around (p : Tariff S) : Filter (Tariff S) where
  sets := {s | ∃ (D : Finset (Menu S)) (δ : ℝ), 0 < δ ∧ ∀ q, Window p D δ q → q ∈ s}
  univ_sets := ⟨∅,1,one_pos,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨D,t,h,g⟩ e
    exact ⟨D,t,h,fun q k => e (g q k)⟩
  inter_sets := by
    rintro _ _ ⟨D,t,h,g⟩ ⟨C,u,w,b⟩
    exact ⟨D ∪ C,min t u,lt_min h w,fun q k =>
      ⟨g q fun A a => (k A (Finset.mem_union_left _ a)).trans (min_le_left ..),
       b q fun A a => (k A (Finset.mem_union_right _ a)).trans (min_le_right ..)⟩⟩

lemma finite_window (h : ∀ᶠ q in around p, V q) :
    ∃ (D : Finset (Menu S)) (δ : ℝ), 0 < δ ∧ ∀ q, Window p D δ q → V q := h

lemma around_self (h : ∀ᶠ q in around p, V q) : V p := by
  obtain ⟨_,_,w,k⟩ := finite_window h
  exact k p (fun A _ => by rw [sub_self,abs_zero];exact w.le)

lemma approaching (p : Tariff S) : Approaches id (around p) p := by
  intro A
  apply Metric.tendsto_nhds.mpr
  intro ε he
  refine ⟨{A},ε/2,half_pos he,fun q h => ?_⟩
  change dist (q A) (p A) < ε
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (h A (Finset.mem_singleton_self _)) (half_lt_self he)

lemma around_all {α : Type*} [Finite α] {w : Tariff S → α → Prop}
    (h : ∀ a, ∀ᶠ q in around p, w q a) :
    ∀ᶠ q in around p, ∀ a, w q a := eventually_all.mpr h


end
end Ledger
