import PartialInterpolation

/- The error coefficient can be halved in the pseudometric setting. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S : Type} 
    {τ : Tariff S} {p n : ℕ} {ρ η : ℝ} {D : Finset S} {a b z : S}

lemma FourMetric.improve_aux (f : FourMetric τ p ρ D n a b z η)
    (hab : 0 < τ.gap a b) (ha : a ∈ D) (hb : b ∈ D) (hz : z ∈ D)
    {Z I : Type} [Finite Z] [Fintype I] {L R M : Board S Z} (w : Travel τ D n L R M)
    {x : I × Z → ℤ} {h k l m : ℝ}
    (u : Tight τ.book p ρ (withinSet D) (atSite a I L) x h)
    (v : Tight τ.book p ρ (withinSet D) (atSite b I L) x k)
    (q : Tight τ.book p ρ (withinSet D) (atSite a I R) x l)
    (r : Tight τ.book p ρ (withinSet D) (atSite b I R) x m) :
    Tight τ.book p ρ (withinSet D) (atSite z I M) x
      (mix (η/2) h k l m+τ.book.toll D) := by
  obtain ⟨J⟩ := balance_exists I (hab) (pivot h k l m)
  have w' := w.append (supp_line ha hb J.R)
  have h₁ := J.up_fixed u v
  have h₂ := J.up_fixed q r
  have h₃ := J.down_fixed u v
  have h₄ := J.down_fixed q r
  exact J.recover ⟨ha,hb⟩
    ((f w' h₁.1 h₁.2 h₂.1 h₂.2).mono (mix_up ..))
    ((f w' h₃.1 h₃.2 h₄.1 h₄.2).mono (mix_down ..))
    ⟨_,hz⟩ (atSite_supp _ hz w'.support.2.2) (withinSet.inside D)

lemma FourMetric.improve (f : FourMetric τ p ρ D n a b z η)
    (hab : 0 < τ.gap a b) (ha : a ∈ D) (hb : b ∈ D) (hz : z ∈ D) :
    FourMetric τ p ρ D n a b z (η/2) := by
  intro Z I _ _ L R M w x h k l m u v q r
  let _ := Fintype.ofFinite I
  apply Tight.group_limit (G:=τ.book.toll D)
  intro j
  rw [← mix_scale]
  exact f.improve_aux hab ha hb hz (w.blocks j)
    (u.group j) (v.group j) (q.group j) (r.group j)


end
end Ledger
