import ParallelShifts

/- Pointwise minimization over any closed family with bounded wire lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S : Type} [Nonempty S] {J : Type} {P : Tariff S → Prop}

structure ClosedFamily (P : Tariff S → Prop) : Prop where
  bounded (s t : S) : ∃ c, ∀ p, P p → p.gap s t ≤ c
  closed {ι : Type} {F : Filter ι} [F.NeBot] {q : ι → Tariff S} {p : Tariff S} :
    Approaches q F p → (∀ i, P (q i)) → P p

lemma ClosedFamily.minimize (h : ClosedFamily P) (c : Tariff S → J → ℝ)
    (ct : ∀ {ι : Type} {F : Filter ι} [F.NeBot] {q : ι → Tariff S} {p : Tariff S},
      Approaches q F p → ∀ j, Tendsto (fun i => c (q i) j) F (𝓝 (c p j)))
    {p : Tariff S} (hp : P p) :
    ∃ r, P r ∧ c r ≤ c p ∧ ∀ q, P q → c q ≤ c r → c r ≤ c q := by
  let A := {w | ∃ q, P q ∧ c q = w}
  have k : ∀ B ⊆ A, IsChain (fun x y => y ≤ x) B →
      ∀ w ∈ B, ∃ u ∈ A, ∀ v ∈ B, u ≤ v := by
    intro B ba t w hw
    let : Nonempty B := ⟨⟨w,hw⟩⟩
    let : IsCodirectedOrder B := ⟨by
      intro a b
      rcases t.directedOn a.1 a.2 b.1 b.2 with ⟨z,hz,x,y⟩
      exact ⟨⟨z,hz⟩,x,y⟩⟩
    have ex (b : B) : ∃ q, P q ∧ c q = b.val := ba b.2
    choose q hq eq using ex
    have m : Limited q atBot := by
      intro s t
      obtain ⟨u,hu⟩ := h.bounded s t
      exact ⟨u,Eventually.of_forall fun i => hu _ (hq i)⟩
    obtain ⟨F,_,g,r,u⟩ := m.select
    refine ⟨c r,⟨r,h.closed u hq,rfl⟩,?_⟩
    intro v hv j
    apply le_of_tendsto (ct u j)
    filter_upwards [(eventually_le_atBot (⟨v,hv⟩ : B)).filter_mono g] with i hi
    rw [eq i]
    exact hi j
  obtain ⟨w,l,⟨q,hq,rfl⟩,m⟩ := zorn_ge_nonempty₀ A k (c p) ⟨p,hp,rfl⟩
  exact ⟨q,hq,l,fun r hr => m ⟨r,hr,rfl⟩⟩


end
end Ledger
