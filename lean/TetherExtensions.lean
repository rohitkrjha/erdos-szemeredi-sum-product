import TetherCharge

/- All sampled extensions preserve the panel charge. Collapsing the hidden sites gives a universal upper bound. -/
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

lemma parts {z : E ⊕ Grid} (h : z ∈ l.panel j c) :
    (∃ y ∈ l.labels c, Sum.inl y = z) ∨ (∃ y, l.anchor j y = c ∧ Sum.inr y = z) := by
  rcases Finset.mem_union.mp h with f|f
  · exact Or.inl (Finset.mem_image.mp f)
  obtain ⟨y,hy,k⟩ := Finset.mem_image.mp f
  exact Or.inr ⟨y,(Finset.mem_filter.mp hy).2,k⟩

lemma collapse_tether (q : Tariff E) (j : ℕ) :
    (q.pull (Sum.elim id (fun _ : Grid => 0))).tile (l.tether j) ≤ q.tile l.loose := by
  rw [tether,loose,Tariff.tile_prod,Tariff.tile_prod]
  apply Finset.sum_le_sum
  intro c _
  rw [Tariff.flag_fee,Tariff.flag_fee,Tariff.pull_width _ _ _ (l.occupied _ _)]
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply q.width_mono ((l.occupied j c).image _)
  intro z hz
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
  rcases l.parts hy with ⟨a,ha,rfl⟩|⟨a,_,rfl⟩
  · exact Finset.mem_insert_of_mem ha
  exact Finset.mem_insert_self ..

lemma sampled_tether (hm : 0 < m) (i : E → S)
    {v : Tariff (l.Slots m → S)} (h : Bary w (l.Slots m) v) :
    (v.pull (Sum.elim (fixed _ ∘ i) (l.assignment i m))).tile (l.tether (l.a*m)) ≤
      (w.pull i).tile l.reserve := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero l.r := ⟨l.wide.1.ne'⟩
  rw [tether,reserve,Tariff.tile_prod,Tariff.tile_prod]
  apply Finset.sum_le_sum
  intro c _
  rw [Tariff.flag_fee,Tariff.flag_fee,w.pull_width _ _ (l.live c)]
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply h.width _ _ (l.occupied _ _)
  intro x hx t
  rcases l.parts hx with ⟨a,ha,rfl⟩|⟨a,ha,rfl⟩
  · exact Finset.mem_image_of_mem _ ha
  rw [← ha]
  exact Finset.mem_image_of_mem _ (l.pick_in hm a t)


end
end Ledger.Smooth.Layout
