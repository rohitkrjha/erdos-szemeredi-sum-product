import LeastPrices

/- Finite witnesses for a minimal price. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Least
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] {p q : Tariff E} {T : Pack E} {t : ℝ}

theorem finite_tests (h : Least p) (T : Pack E) (ht : 0 < t) :
    ∃ (D : Finset (Pack E)) (L : Finset (E × E)) (δ : ℝ), 0 < δ ∧
      ∀ q : Tariff E, (∀ A ∈ D, q.cost A ≤ p.cost A + δ) →
        (∀ a ∈ L, |q.gap a.1 a.2 - dist a.1 a.2| ≤ δ) → p.cost T ≤ q.cost T + t := by
  by_contra! no
  let J := OrderDual {x : ℝ // 0 < x}
  let : Nonempty J := ⟨⟨1,one_pos⟩⟩
  let I := Finset (Pack E) × Finset (E × E) × J
  choose q u v w using fun i : I => no i.1 i.2.1 i.2.2.val i.2.2.property
  have gap (a b : E) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i in atTop, |(q i).gap a b - dist a b| ≤ ε := by
    filter_upwards [eventually_ge_atTop ((∅,{(a,b)},⟨ε,he⟩) : I)] with i hi
    exact (v i (a,b) (hi.2.1 (Finset.mem_singleton_self _))).trans hi.2.2
  have k : Limited q atTop := by
    intro a b
    refine ⟨dist a b + 1,?_⟩
    filter_upwards [gap a b 1 one_pos] with i hi
    linarith only [(abs_le.mp hi).2]
  obtain ⟨G,_,g,r,l⟩ := k.select
  have m : Isometric r := by
    intro a b
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    refine le_antisymm (le_of_forall_pos_le_add ?_) (abs_nonneg _)
    intro ε he
    rw [zero_add]
    exact le_of_tendsto ((l.gap a b).sub_const _).abs ((gap a b ε he).filter_mono g)
  have b (A : Pack E) : r.cost A ≤ p.cost A := by
    apply le_of_forall_pos_le_add
    intro ε he
    apply le_of_tendsto (l.cost A)
    filter_upwards [(eventually_ge_atTop (({A},∅,⟨ε,he⟩) : I)).filter_mono g] with i hi
    exact (u i A (hi.1 (Finset.mem_singleton_self _))).trans (add_le_add le_rfl hi.2.2)
  have e : p = r := by
    apply h.low r m
    intro A
    apply r.upper
    intro x hx
    have z := b x.read
    rw [Tariff.cost,Tariff.cost,Tile.make_read] at z
    exact z.trans (p.given (Menu.Gives.of_mem hx))
  have c : r.cost T + t ≤ p.cost T := le_of_tendsto ((l.cost T).add_const _)
    (Eventually.of_forall fun i => (w i).le)
  rw [← e] at c
  linarith


end
end Ledger.Least
