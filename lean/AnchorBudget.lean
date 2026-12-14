import TetherCharge

/- A single large excess on any panel pays the whole target budget. -/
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
variable {c : E} {u : Tariff (E ⊕ Grid)}

def margin := l.ε/2 * log 2

omit [NormedSpace ℝ E] in
lemma margin_pos : 0 < l.margin :=
  mul_pos (half_pos l.safe.pos) (Real.log_pos (by norm_num))

lemma difference (u : Tariff (E ⊕ Grid)) (j : ℕ) (hc : c ∈ l.centers) :
    (u.width (l.panel j c) - (u.pull Sum.inl).width (l.labels c)) * log 2 ≤
      u.tile (l.tether j) - (u.pull Sum.inl).tile l.reserve := by
  rw [tether,reserve,Tariff.tile_prod,Tariff.tile_prod,← Finset.sum_sub_distrib]
  simp only [Tariff.flag_fee,← sub_mul]
  exact Finset.single_le_sum (f:=fun z => (u.width (l.panel j z) -
    (u.pull Sum.inl).width (l.labels z)) * log 2)
    (fun z _ => mul_nonneg (sub_nonneg.mpr (l.base_le ..)) (Real.log_nonneg (by norm_num))) hc

lemma close_hidden (h : l.Ready (u.pull Sum.inl))
    (e : u.tile (l.tether j) - (u.pull Sum.inl).tile l.reserve ≤ l.margin)
    (x : Grid) (hx : size x ≤ l.radius j) :
    u.gap (Sum.inr x) (Sum.inl (l.anchor j x)) ≤ l.ε := by
  apply (u.in_flag (l.site_in hx) (l.old_in (l.groups.center _) j)).trans
  have k := l.anchor_in j x
  have b := (mul_le_mul_iff_left₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp
    ((l.difference u j k).trans e)
  linarith only [b,h.2.2 _ k]

omit [NormedSpace ℝ E] in
lemma funding : ∃ A : ℕ, (l.H:ℝ)^2 * (p.cost T - 2) ≤ A*l.margin := by
  obtain ⟨A,h⟩ := exists_nat_gt ((l.H:ℝ)^2 * (p.cost T - 2) / l.margin)
  exact ⟨A,((div_lt_iff₀ l.margin_pos).mp h).le⟩

lemma total (hp : Least p) (hj : 0 < j) (h : l.Ready (u.pull Sum.inl))
    {A : ℕ} (ha : (l.H:ℝ)^2 * (p.cost T - 2) ≤ A*l.margin) :
    (l.H:ℝ)^2 * (p.cost T - 2) * j ≤ Work (u.pull Sum.inr) l.d.v (l.H*j) T +
     (A*j:ℝ)*(u.tile (l.tether j) - (u.pull Sum.inl).tile l.reserve) := by
  rcases le_total (u.tile (l.tether j) - (u.pull Sum.inl).tile l.reserve) l.margin with e|e
  · exact (l.forced hp hj h (l.close_hidden h e)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr (l.lower u j))))
  have m : 0 ≤ Work (u.pull Sum.inr) l.d.v (l.H*j) T :=
    Finset.sum_nonneg fun _ _ => Tariff.cost_pos _ _
  have z := ha.trans (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg A))
  linarith only [m,mul_le_mul_of_nonneg_right z (Nat.cast_nonneg j)]


end
end Ledger.Smooth.Layout
