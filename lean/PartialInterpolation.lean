import MidpointSchedule
import OneMidpointMove

/- Induction on moving legs, starting with separate convexity. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S : Type} 

def Halfway (τ : Tariff S) (p : ℕ) (ρ : ℝ) (D : Finset S) (n : ℕ) : Prop :=
  ∀ {Z : Type} [Finite Z] {L R M : Board S Z}, Travel τ D n L R M →
    ∀ {x : Z → ℤ} {h m : ℝ},
    Tight τ.book p ρ (withinSet D) L x h → Tight τ.book p ρ (withinSet D) R x m →
    Tight τ.book p ρ (withinSet D) M x ((h+m)/2)

def FourMetric (τ : Tariff S) (p : ℕ) (ρ : ℝ) (D : Finset S) (n : ℕ)
    (a b z : S) (η : ℝ) : Prop :=
  ∀ {Z I : Type} [Finite Z] [Finite I] {L R M : Board S Z}, Travel τ D n L R M →
    ∀ {x : I × Z → ℤ} {h k l m : ℝ},
    Tight τ.book p ρ (withinSet D) (atSite a I L) x h →
    Tight τ.book p ρ (withinSet D) (atSite b I L) x k →
    Tight τ.book p ρ (withinSet D) (atSite a I R) x l →
    Tight τ.book p ρ (withinSet D) (atSite b I R) x m →
    Tight τ.book p ρ (withinSet D) (atSite z I M) x (mix η h k l m)

variable {τ : Tariff S} {p n : ℕ} {ρ η : ℝ} {D : Finset S} {a b z : S}

lemma Halfway.along {Z I : Type} [Finite Z] [Finite I] {L R M : Board S Z}
    (h : Halfway τ p ρ D n) (w : Travel τ D n L R M) (ha : a ∈ D)
    {x : I × Z → ℤ} {u v : ℝ}
    (hu : Tight τ.book p ρ (withinSet D) (atSite a I L) x u)
    (hv : Tight τ.book p ρ (withinSet D) (atSite a I R) x v) :
    Tight τ.book p ρ (withinSet D) (atSite a I M) x ((u+v)/2) := by
  have hs : (Board.atom a I).supp ⊆ D :=
    (Board.supp_atom _ _).trans (Set.singleton_subset_iff.mpr ha)
  have t := h (w.append hs) (x:=x ∘ Prod.swap)
    (hu.pull (f:=Prod.swap) (fun _ _ _ h => ⟨h.2,h.1⟩) (fun _ => rfl))
    (hv.pull (f:=Prod.swap) (fun _ _ _ h => ⟨h.2,h.1⟩) (fun _ => rfl))
  exact t.pull (f:=Prod.swap) (fun _ _ _ h => ⟨h.2,h.1⟩) (fun _ => rfl)

lemma Halfway.start (h : Halfway τ p ρ D n) (hg : τ.Mid a b z) (hab : 0 < τ.gap a b)
    (ha : a ∈ D) (hb : b ∈ D) (hz : z ∈ D) :
    FourMetric τ p ρ D n a b z (1/4) := by
  intro Z I _ _ L R M w x u v f g e₁ e₂ e₃ e₄
  let := Fintype.ofFinite I
  rw [mix_quarter]
  exact h.along w hz (single_mid hg hab ha hb hz w.support.1 e₁ e₂)
    (single_mid hg hab ha hb hz w.support.2.1 e₃ e₄)


end
end Ledger
