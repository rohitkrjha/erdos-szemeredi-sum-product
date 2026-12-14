import MetricSplitting

/- Single-leg midpoint convexity for positive wire distance. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S I Z : Type} [Fintype I] [Finite Z]
    {τ : Tariff S} {p : ℕ} {ρ h k c : ℝ} {F : S → S → Prop} {C : Board S Z}
    {x : I × Z → ℤ} {a b z : S} {D : Finset S}
namespace Balance
variable (M : Balance I (τ.gap a b) c)

lemma up_mid (hg : τ.Mid a b z) (v : Tight τ.book p ρ F (atSite b I C) x k) :
    Tight τ.book p ρ F (wired z a b I M.R C) (M.up x)
      (k+c/2+τ.book.cost a b M.R) := by
  refine (v.send a z M.plus).mono ?_
  rw [τ.edge_book,τ.edge_book,τ.edge_book,hg.1,hg.2]
  linarith only [M.upper]

lemma down_mid (hg : τ.Mid a b z) (u : Tight τ.book p ρ F (atSite a I C) x h) :
    Tight τ.book p ρ F (wired z a b I M.R C) (M.down x)
      (h-c/2+τ.book.cost a b M.R) := by
  refine (u.send b z M.minus).reverse_ends.mono ?_
  rw [τ.edge_book,τ.edge_book,τ.edge_book,τ.gap_swap b z,τ.gap_swap z a,hg.1,hg.2]
  linarith only [M.lower]

end Balance

lemma via_mid (hg : τ.Mid a b z) (hab : 0 < τ.gap a b) (hR : F a b)
    (hz : z ∈ D) (hs : C.supp ⊆ D) (hr : Inside D F)
    (u : Tight τ.book p ρ F (atSite a I C) x h) (v : Tight τ.book p ρ F (atSite b I C) x k) :
    Tight τ.book p ρ F (atSite z I C) x ((h+k)/2+τ.book.toll D) := by
  obtain ⟨M⟩ := balance_exists I (hab) (h-k)
  refine M.recover hR ((M.up_mid hg v).mono (le_of_eq (by ring)))
    ((M.down_mid hg u).mono (le_of_eq (by ring))) ⟨_,hz⟩ ?_ hr
  exact atSite_supp _ hz (hr.extra hs hR M.R)


section
lemma single_mid (hg : τ.Mid a b z) (hab : 0 < τ.gap a b)
    (ha : a ∈ D) (hb : b ∈ D) (hz : z ∈ D) (hs : C.supp ⊆ D)
    (u : Tight τ.book p ρ (withinSet D) (atSite a I C) x h)
    (v : Tight τ.book p ρ (withinSet D) (atSite b I C) x k) :
    Tight τ.book p ρ (withinSet D) (atSite z I C) x ((h+k)/2) := by
  apply Tight.group_limit (G:=τ.book.toll D)
  intro n
  exact (via_mid hg hab (show withinSet D a b from ⟨ha,hb⟩) hz ((C.supp_pow _).trans hs)
    (withinSet.inside D) (u.group n) (v.group n)).mono (le_of_eq (by ring))

end

end
end Ledger
