import BoardArrayBudget
import WordLength

/- All choices up to and including r precede the word length.
Only linear lower bounds on r are needed. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace BaseScale
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement ArrayBudget WordLength WordComparison Filter

def unit (K _t : ℝ) := flare*K/100
def fixed (g t ζ : ℝ) := buffer g t ζ + 2*tax g t + 1 + 3*log 2

structure Base (M₀ a k l r h : ℕ) (ζ β K g t : ℝ) : Prop where
  magnitude : 2 + 200*M₀ ≤ K
  size : g = 4^h
  far : 1 ≤ g
  cross : 4*K ≤ β*(g-1)*log 2/4
  pos : 0 < t
  above : t ≤ 1
  good : Advantage g t
  tilt : t*(16*K+M₀*(21+g)+3) ≤ β*log 2/8
  rpos : 1 ≤ (r:ℝ)
  first : (k:ℝ) ≤ ArrayBudget.rate r
  last : (l:ℝ) ≤ ArrayBudget.rate r
  seats : dist (M t) (T g) ≤ (K-20*M₀)*r
  axis : dist (M t) (T g) + tax g t + 2*log 2 ≤ β*log 2/8 * r
  win : dist (M t) (T g) + fixed g t ζ + dist A (T g)*a ≤ unit K t * r
  root : 288*K ≤ (unit K t)^2*r

omit F in
lemma grow {c : ℝ} (hc : 0 < c) (u : ℝ) :
    ∀ᶠ r : ℕ in atTop, u ≤ c*r := by
  obtain ⟨R,hr⟩ := exists_nat_gt (u/c)
  filter_upwards [eventually_ge_atTop R] with r h
  rw [mul_comm,← div_le_iff₀ hc]
  exact hr.le.trans (Nat.cast_le.mpr h)
omit F in
lemma choose (src : Source) (M₀ a k l R : ℕ) (ζ : ℝ) {β : ℝ} (hb : 0 < β) :
    ∃ r ≥ R, ∃ h : ℕ, ∃ K g t : ℝ, ∃ D : Drawing, @Base D M₀ a k l r h ζ β K g t := by
  let K : ℝ := 2 + 200*M₀
  have hk : 0 < K := by unfold K; positivity
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt (16*K/(β*log 2)+1) (by norm_num : (1:ℝ)<4)
  let g : ℝ := 4^h
  have hg : 1 ≤ g := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)
  have hr : 4*K ≤ β*(g-1)*log 2/4 := by
    change 16*K/(β*log 2)+1 < g at hh
    rw [← lt_sub_iff_add_lt,div_lt_iff₀ (by positivity)] at hh
    linarith only [hh]
  let c := 16*K+M₀*(21+g)+3
  have hc : 0 < c := by have := zero_lt_one.trans_le hg; unfold c; positivity
  have hh₀ : h ≠ 0 := by
    intro e
    rw [e,pow_zero] at hh
    exact (not_lt.mpr (le_add_of_nonneg_left (by positivity))) hh
  have he : g = 2*2^(2*h-1) := by
    unfold g
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,mul_comm (2:ℝ),← pow_succ,
      show 2*h-1+1=2*h by omega]
  obtain ⟨D,t,ht,hle,ha⟩ := Placement.choose src (2*h-1) he
    (show 0 < min 1 (β*log 2/8/c) by positivity)
  have htc : t*c ≤ β*log 2/8 := (le_div_iff₀ hc).mp (hle.trans (min_le_right ..))
  have hu : 0 < unit K t := by have := ha.pos; unfold unit; positivity
  have hm : 0 < K - 20*M₀ := by unfold K; linarith [Nat.cast_nonneg (α:=ℝ) M₀]
  obtain ⟨r,hR,h1,hk',hl',hs,hax,hw,hq⟩ := ((eventually_ge_atTop R).and
    ((grow zero_lt_one 1).and ((grow (show 0 < log 2/2 by positivity) k).and
      ((grow (show 0 < log 2/2 by positivity) l).and
        ((grow hm (dist (M t) (T g))).and
          ((grow (show 0 < β*log 2/8 by positivity) (dist (M t) (T g)+tax g t+2*log 2)).and
            ((grow hu (dist (M t) (T g)+fixed g t ζ+dist A (T g)*a)).and
              (grow (sq_pos_of_pos hu) (288*K))))))))).exists
  refine ⟨r,hR,h,K,g,t,D,le_rfl,rfl,hg,hr,ht,hle.trans (min_le_left ..),ha,htc,
    by simpa using h1,?_,?_,hs,hax,hw,hq⟩
  · unfold ArrayBudget.rate
    linarith only [hk']
  unfold ArrayBudget.rate
  linarith only [hl']

end
end BaseScale
