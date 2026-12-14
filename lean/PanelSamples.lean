import FixedLayout

/- The label used for each simultaneous sample belongs to the panel of the original location. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Smooth.Layout
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : Tariff E} {T : Pack E}
    {S : Type} {j m : ℕ} {x : Grid}
variable (l : Layout p T) {w : Tariff S} {i : E → S} {g : Grid → S}

abbrev Slots (m : ℕ) := Toss m (l.r*m)

def pick (m : ℕ) (x : Grid) (t : l.Slots m) :=
  if size x + 4*(l.r*m:ℝ) ≤ l.radius (l.a*m) then l.sample (l.a*m) (x + noise t)
  else l.anchor (l.a*m) x

lemma pick_in (hm : 0 < m) (x : Grid) (t : l.Slots m) :
    l.pick m x t ∈ l.labels (l.anchor (l.a*m) x) := by
  unfold pick
  split
  · rename_i hx
    have f := size_noise t
    push_cast at f
    have b : size (x+noise t) ≤ l.radius (l.a*m) :=
      (size_add ..).trans ((add_le_add le_rfl f).trans hx)
    have c := Nat.mul_pos l.groups.pos hm
    refine l.groups.join _ _ (l.in_range c ((le_add_of_nonneg_right (by positivity)).trans hx))
      (l.in_range c b) ?_
    rw [Net.loc_add,dist_eq_norm,add_sub_cancel_left]
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (m:ℝ))).mp
    have h := (l.d.loc_norm c (noise t)).trans (mul_le_mul_of_nonneg_left f l.d.positive.le)
    rw [Nat.cast_mul] at h
    linarith only [h]
  exact l.groups.center _

omit [NormedSpace ℝ E] in
lemma slack (m : ℕ) (hx : size x ≤ 2 * ((l.H*(l.a*m):ℕ):ℝ)) :
    size x + l.d.rim m l.r ≤ l.radius (l.a*m) := by
  have ge : (m:ℝ) ≤ l.a*m := by
    apply le_mul_of_one_le_left (by positivity)
    exact_mod_cast l.groups.pos
  have h := mul_le_mul_of_nonneg_left ge
    (by have := l.d.positive; positivity : 0 ≤ l.d.M + 4*l.r)
  unfold radius Net.zone Net.rim
  push_cast at hx ⊢
  linarith only [hx,h]

lemma pick_used (hm : 0 < m) (hx : size x ≤ 2 * ((l.H*(l.a*m):ℕ):ℝ))
    (y : Grid) (hy : size y ≤ l.d.M) :
    l.pick m (x+y) = blurred m l.r (l.sample (l.a*m)) (x+y) := by
  have ge : l.d.M ≤ l.d.M * m := le_mul_of_one_le_right l.d.positive.le
    (by exact_mod_cast hm)
  have e := l.slack m hx
  unfold Net.rim at e
  have d : size (x+y) + 4*(l.r*m:ℝ) ≤ l.radius (l.a*m) := by
    linarith only [e,ge,hy,size_add x y]
  funext t
  simp only [pick,ite_eq_left d,blurred]


end
end Ledger.Smooth.Layout
