import SelectPriceLimit

/- A base point bounds all gaps. A limit preserves any site conditions imposed eventually. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
variable {S R T : Type} {ι : Type*} {F : Filter ι} {q : ι → Tariff S} {p : Tariff S}

lemma Limited.basepoint (s : S) (h : ∀ t, ∃ c : ℝ, ∀ᶠ i in F, (q i).gap s t ≤ c) :
    Limited q F := by
  intro a b
  obtain ⟨u,hu⟩ := h a
  obtain ⟨v,hv⟩ := h b
  refine ⟨u+v,?_⟩
  filter_upwards [hu,hv] with i hi hj
  exact ((q i).gap_triangle a s b).trans (add_le_add (((q i).gap_swap a s).trans_le hi) hj)

lemma Approaches.packs [F.NeBot] (h : Approaches q F p) {r : Tariff R}
    {f : R → S} (k : ∀ W, ∀ᶠ i in F, ((q i).pull f).cost W = r.cost W) :
    p.pull f = r := by
  ext A
  exact (p.pull f).equal (fun W => tendsto_nhds_unique ((h.pull f).cost W)
    (tendsto_const_nhds.congr' ((k W).mono fun _ e => e.symm))) A

lemma Approaches.mid [F.NeBot] (h : Approaches q F p) {a b z : S}
    (k : ∀ᶠ i in F, (q i).Mid a b z) : p.Mid a b z := by
  constructor
  · exact tendsto_nhds_unique (h.gap a z)
      (((h.gap a b).div_const 2).congr' (k.mono fun _ t => t.1.symm))
  exact tendsto_nhds_unique (h.gap z b)
    (((h.gap a b).div_const 2).congr' (k.mono fun _ t => t.2.symm))

lemma Tariff.Mid.pull {a b z : R} {f : R → S} (h : p.Mid (f a) (f b) (f z)) :
    (p.pull f).Mid a b z := by simpa only [Mid,pull_gap] using h

lemma Tariff.Mid.image {r : Tariff R} {a b z : R} {f : R → S} (h : r.Mid a b z)
    (e : p.pull f = r) : p.Mid (f a) (f b) (f z) := h.map e

lemma Tariff.pull_same {f g : R → S} {W : Pack R}
    (h : ∀ i ∈ W.B.supp, f i = g i) :
    (p.pull f).cost W = (p.pull g).cost W := by
  simp only [Tariff.pull_cost,Pack.send,Board.map_same h]

end
end Ledger
