import LocalEndpoint

/- The n copies of a distinguished leg can be treated as one leg
with an alphabet of words. The regrouping respects all sites. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S I Z : Type} [Finite I] [Finite Z] {H : Book S} {p n : ℕ}
    {ρ h : ℝ} {F : S → S → Prop} {C : Board S Z} {x : I × Z → ℤ} {a : S}

def grouped (x : I × Z → ℤ) (n : ℕ) (u : (Fin n → I) × (Fin n → Z)) :=
  ∏ i, x (u.1 i,u.2 i)

lemma Tight.group (h₀ : Tight H p ρ F (atSite a I C) x h) (n : ℕ) :
    Tight H p ρ F (atSite a (Fin n → I) (C.pow n)) (grouped x n) (n*h) := by
  apply (h₀.power n).pull (f:=fun u i => (u.1 i,u.2 i))
  · intro s u v e i
    exact ⟨fun h => congrFun (e.1 h) i,e.2 i⟩
  · exact fun _ => rfl

lemma Tight.ungroup (hn : 0 < n)
    (h₀ : Tight H p ρ F (atSite a (Fin n → I) (C.pow n)) (grouped x n) (n*h)) :
    Tight H p ρ F (atSite a I C) x h := by
  apply Tight.root hn
  exact h₀.pull (f:=fun u => (Prod.fst ∘ u,Prod.snd ∘ u))
    (fun _ _ _ e => ⟨fun h => funext fun i => (e i).1 h,fun i => (e i).2⟩) (fun _ => rfl)

lemma Tight.group_limit {G : ℝ} (h₀ : ∀ n : ℕ,
    Tight H p ρ F (atSite a (Fin n → I) (C.pow n)) (grouped x n) (n*h+G)) :
    Tight H p ρ F (atSite a I C) x h := by
  apply Tight.tight
  intro ε he
  obtain ⟨n,hn,hg⟩ := ((Filter.eventually_gt_atTop (0:ℕ)).and (big he G)).exists
  apply Tight.ungroup hn
  exact (h₀ n).mono (by linarith only [hg])


end
end Ledger
