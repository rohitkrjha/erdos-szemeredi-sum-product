import FourPointSlack

/- A chord estimate gives a strict bound on nearby secant slopes. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
variable {S R T : Type} {ι : Type*} {F : Filter ι} {q : ι → Tariff S} {p : Tariff S}

open Sum
variable {I : Type}

variable {a b x y : S} {v w : ℝ → S} {ε t s : ℝ}

variable {z : S} {k L : ℝ}

def GoodSlope (p : Tariff S) (a b z : S) (v : ℝ → S) (k t : ℝ) :=
  0 < t ∧ t < 1 ∧ p.gap a z < t*k+p.gap (v t) z ∧ p.gap b z < (1-t)*k+p.gap (v t) z

lemma Interior.slope (h : Interior p a b z v t) (d : 0 < p.gap a b) :
    ∃ k, 0 ≤ k ∧ k < p.gap a b ∧ GoodSlope p a b z v k t := by
  let A := (p.gap a z - p.gap (v t) z) / t
  let B := (p.gap b z - p.gap (v t) z) / (1-t)
  have ht := h.1
  have hk := sub_pos.mpr h.2.1
  have l : A < p.gap a b := (div_lt_iff₀ ht).mpr (by linarith only [h.2.2.1])
  have r : B < p.gap a b := (div_lt_iff₀ hk).mpr (by linarith only [h.2.2.2])
  obtain ⟨k,x,y⟩ := exists_between (max_lt d (max_lt l r))
  obtain ⟨w,t'⟩ := max_lt_iff.mp x
  obtain ⟨u,v'⟩ := max_lt_iff.mp t'
  exact ⟨k,w.le,y,ht,h.2.1,by linarith only [(div_lt_iff₀ ht).mp u],
    by linarith only [(div_lt_iff₀ hk).mp v']⟩

lemma GoodSlope.in_order (l : Arc p a b v) (u : GoodSlope p a b z v k t)
    (w : GoodSlope p a b z v k s) (e : t ≤ s) :
    |p.gap (v t) z - p.gap (v s) z| ≤ k * |t-s| := by
  obtain ⟨ht,ht',_,hb⟩ := u
  obtain ⟨hs,hs',ha,_⟩ := w
  have g := l.chord z (l:=0) le_rfl hs.le hs'.le
    (show 0 ≤ t/s by positivity) ((div_le_one hs).mpr e)
  rw [mul_zero,zero_add,div_mul_cancel₀ _ hs.ne',
    ← Tariff.gap_eq l.at_zero (p.gap_self z)] at g
  have a₁ : p.gap (v t) z - p.gap (v s) z ≤ k*(s-t) := by
    apply le_of_mul_le_mul_right _ hs
    have i := g
    field_simp at i
    linarith only [i,mul_le_mul_of_nonneg_right ha.le (sub_nonneg.mpr e)]
  have hs1 := sub_pos.mpr ht'
  have k' := l.chord z ht.le ht'.le le_rfl
    (show 0 ≤ (s-t)/(1-t) from div_nonneg (sub_nonneg.mpr e) hs1.le)
    ((div_le_one hs1).mpr (by linarith))
  have w' : (1-(s-t)/(1-t))*t+(s-t)/(1-t)*1 = s := by field_simp;ring
  rw [w',← Tariff.gap_eq l.at_one (p.gap_self z)] at k'
  have a₂ : p.gap (v s) z - p.gap (v t) z ≤ k*(s-t) := by
    apply le_of_mul_le_mul_right _ hs1
    have i := k'
    field_simp at i
    linarith only [i,mul_le_mul_of_nonneg_right hb.le (sub_nonneg.mpr e)]
  rw [abs_sub_comm t,abs_of_nonneg (sub_nonneg.mpr e),abs_le]
  exact ⟨by linarith only [a₂],a₁⟩

lemma GoodSlope.diff (l : Arc p a b v) (u : GoodSlope p a b z v k t)
    (w : GoodSlope p a b z v k s) :
    |p.gap (v t) z - p.gap (v s) z| ≤ k * |t-s| := by
  rcases le_total t s with e|e
  · exact u.in_order l w e
  rw [abs_sub_comm,abs_sub_comm t]
  exact w.in_order l u e

end
end Ledger
