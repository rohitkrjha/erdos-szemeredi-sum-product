import LimitedPrices

/- Select a common convergent refinement. All finite formulas pass to the same limit. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
variable {S R T : Type} {ι : Type*} {F : Filter ι} {q : ι → Tariff S} {p : Tariff S}

lemma Limited.select [Nonempty S] [F.NeBot] (h : Limited q F) :
    ∃ (G : Filter ι) (_ : G.NeBot), G ≤ F ∧ ∃ p, Approaches q G p := by
  let U := Ultrafilter.of F
  have e : (U : Filter ι) ≤ F := Ultrafilter.of_le F
  refine ⟨U,inferInstance,e,?_⟩
  have k (A : Menu S) : ∃ x, Tendsto (fun i => q i A) (U : Filter ι) (𝓝 x) := by
    obtain ⟨c,hc⟩ := h.menu A
    let v : ι → ℝ := fun i => q i A
    have g : (↑(U.map v) : Filter ℝ) ≤ Filter.principal (Set.Icc 0 c) := by
      rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
      exact (hc.filter_mono e).mono (fun i hi => ⟨(q i).positive A,hi⟩)
    obtain ⟨x,_,w⟩ := isCompact_Icc.ultrafilter_le_nhds _ g
    rw [Ultrafilter.coe_map] at w
    exact ⟨x,w⟩
  choose r hr using k
  exact limit_tariff r hr

lemma Approaches.gap (h : Approaches q F p) (s t : S) :
    Tendsto (fun i => (q i).gap s t) F (𝓝 (p.gap s t)) := by
  have w := (h (just (bit s t))).div_const (log 2)
  simpa only [Tariff.bit_cost,mul_div_cancel_right₀ _
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'] using w

lemma Approaches.pull (h : Approaches q F p) (f : R → S) :
    Approaches (fun i => (q i).pull f) F (p.pull f) := fun A => h (send f A)

lemma Approaches.cost (h : Approaches q F p) (W : Pack S) :
    Tendsto (fun i => (q i).cost W) F (𝓝 (p.cost W)) := h (just (Tile.make W))

lemma Approaches.width (h : Approaches q F p) (D : Finset S) :
    Tendsto (fun i => (q i).width D) F (𝓝 (p.width D)) :=
  (h (just (Tile.diag (Subtype.val : ↥D → S) (Fin 2)))).div_const _

lemma Approaches.unique [F.NeBot] (h : Approaches q F p) {r : Tariff S}
    (k : Approaches q F r) : p = r := Tariff.ext fun A => tendsto_nhds_unique (h A) (k A)

lemma Approaches.preserves [F.NeBot] (h : Approaches q F p) {r : Tariff R}
    {f : R → S} (k : ∀ A, ∀ᶠ i in F, (q i).pull f A = r A) :
    p.pull f = r :=
  (h.pull f).unique (fun A => tendsto_const_nhds.congr' ((k A).mono fun _ e => e.symm))

end
end Ledger
