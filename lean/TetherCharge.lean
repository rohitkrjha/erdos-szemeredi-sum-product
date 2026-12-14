import PanelFlag
import FineAnchors

/- The anchor-only baseline and its extension to all hidden points. -/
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

def domain (j : ℕ) := Classical.choose (covers (l.radius j))
def panel (j : ℕ) (c : E) : Finset (E ⊕ Grid) :=
  (l.labels c).image Sum.inl ∪ ((l.domain j).filter (fun x => l.anchor j x = c)).image Sum.inr

def reserve : Tile E := ∏ c ∈ l.centers, flag (l.labels c)
def loose : Tile E := ∏ c ∈ l.centers, flag (insert 0 (l.labels c))
def tether (j : ℕ) := ∏ c ∈ l.centers, flag (l.panel j c)

omit [NormedSpace ℝ E] in
lemma mem_domain (j : ℕ) (x : Grid) : x ∈ l.domain j ↔ size x ≤ l.radius j :=
  Classical.choose_spec (covers _) _

omit [NormedSpace ℝ E] in
lemma live (c : E) : (l.labels c).Nonempty := ⟨c,l.groups.center _⟩

lemma old_in {z : E} (hz : z ∈ l.labels c) (j : ℕ) : Sum.inl z ∈ l.panel j c :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)

lemma site_in (hx : size x ≤ l.radius j) : Sum.inr x ∈ l.panel j (l.anchor j x) :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
    ⟨(l.mem_domain _ _).mpr hx,rfl⟩))

lemma occupied (j : ℕ) (c : E) : (l.panel j c).Nonempty :=
  ⟨_,l.old_in (l.groups.center c) j⟩

lemma base_le (u : Tariff (E ⊕ Grid)) (j : ℕ) (c : E) :
    (u.pull Sum.inl).width (l.labels c) ≤ u.width (l.panel j c) := by
  rw [u.pull_width _ _ (l.live c)]
  let _ : DecidableEq (E ⊕ Grid) := fun _ _ => Classical.propDecidable _
  apply u.width_mono
  · exact Finset.image_nonempty.mpr (l.live c)
  intro z hz
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
  exact l.old_in hy _

lemma lower (u : Tariff (E ⊕ Grid)) (j : ℕ) : (u.pull Sum.inl).tile l.reserve ≤ u.tile (l.tether j) := by
  rw [reserve,tether,Tariff.tile_prod,Tariff.tile_prod]
  apply Finset.sum_le_sum
  intro c _
  rw [Tariff.flag_fee,Tariff.flag_fee]
  exact mul_le_mul_of_nonneg_right (l.base_le u j c) (Real.log_nonneg (by norm_num))


end
end Ledger.Smooth.Layout
