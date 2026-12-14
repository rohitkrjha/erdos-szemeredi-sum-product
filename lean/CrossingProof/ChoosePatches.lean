import CrossingProof.RenewPart
import CrossingProof.RetainPart
import CrossingProof.Tariffs

/- Chapter 8. §8.4. Build the list of alternatives and charge vector for each old description. The expansion holds for every boundary message, before any clipping. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params

open CutDeck
variable (p : Params)
variable {D : Type} {b : ℕ} {U : CutDeck b D p.rate p.K} {w Z n : ℕ}

lemma alternatives (h : Ready U w Z n) (patch : p.CanPatch w) (d : U.Desc) :
    ∃ (c : ℕ) (a : Fin c → Alt d), c ≤ 2^(2*patchBits w) ∧
      (∀ i, p.AltBounds w (a i)) ∧
      ∀ y, (d.value y : ℝ) = ∑ i, (2:ℝ) ^ (a i).e * (a i).value y := by
  by_cases keep : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)
  · refine ⟨1,fun _ => p.cooled d,Nat.one_le_pow _ _ (by decide),
      fun _ => p.cooled_bounds h d keep,?_⟩
    intro y
    change _ = ∑ _ : Fin 1, (2:ℝ) ^ (0:ℤ) * d.value y
    simp
  have zero := Nat.eq_zero_of_not_pos (mt Or.inl keep)
  have small (v) : (d.rule v).Small (patchBits w) :=
    h.clean _ (Nat.eq_zero_of_not_pos fun a => keep (Or.inr ⟨v,a⟩))
  obtain ⟨c,t,hc,ht,he⟩ := patch (d.card.trans_le d.small) d.W.G d.rule small
    (d.k_pos zero) d.W.stub d.W.inj d.W.fixed
  exact ⟨c,fun i => p.fresh d zero (t i) (ht i),hc,
    fun i => p.fresh_bounds d zero (t i) (ht i),he⟩

structure Correct (w Z n : ℕ) (G : CostGate D) (A : U.Catalog (Extended D)) : Prop where
  ready : Ready U w Z n
  count : ∀ d, A.count d ≤ 2^(2*patchBits w)
  alt : ∀ d i, p.AltBounds w (A.alt d i)
  exact_expansion : ∀ (d : U.Desc) y, (d.value y : ℝ) = ∑ i : A.J d, (2:ℝ) ^ (A.alt d i).e * (A.alt d i).value y
  charge : ∀ d i, A.charge d i = p.tariff w G d.cost (d.mass p.q) (A.alt d i).e

lemma catalog (h : Ready U w Z n) (patch : p.CanPatch w) (G : CostGate D) :
    ∃ A : U.Catalog (Extended D), p.Correct w Z n G A := by
  choose c a hc ha he using p.alternatives h patch
  let f (d : U.Desc) i := p.tariff w G d.cost (d.mass p.q) (a d i).e
  exact ⟨⟨c,a,f⟩,h,hc,ha,he,fun _ _ => rfl⟩

end SumProductProof.Grammar.Params

end

