import CrossingProof.PanelPlan
import CrossingProof.ScheduleRoom

/- Chapter 8. §8.4. Choose one lower bound on the round count before seeing the family. Every patch width in the iteration then lies beyond the replacement threshold. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params

variable (p : Params) (m z t : ℕ) (s : Scale)
open Filter Scale

theorem plan (e : ℕ) (a : p.a = 2^(m+20000))
    (patch : ∀ᶠ w in atTop, Patch.CanExpand p.K p.M p.L p.H w) :
    ∀ᶠ s in large, p.Plan m z t s e := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp patch
  filter_upwards [large_B (4*p.a*p.K),initial_slack m t,large_B (12*p.K),
    width_slack t (p.K*p.q^p.K+p.B) ((p.H+p.M)*2),depth_slack p z t,
    label_slack p m t e,large_B k,dim_bound,pow_small 2,width_slack t 3 (p.K+1),
    (cap_short p t).tight] with s reserve ini basic buf depth labels wk n small bits charges
  have h : s.B 1 ≤ s.B (t+1) := s.B_mono (by omega)
  refine ⟨a,reserve,ini,basic.trans h,?_,depth,labels.trans (Nat.pow_le_pow_right (by decide) h),
    ?_,n.trans small.le,by rwa [add_comm],charges⟩
  · rw [buffer,patchBits,← mul_assoc]
    exact buf.trans (s.B_mono (by omega))
  intro w hw
  exact hk _ (((wk.trans h).trans hw).trans (by unfold patchBits; omega))

end SumProductProof.Grammar.Params

end

