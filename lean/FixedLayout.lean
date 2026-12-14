import AnchorPanels
import AmplificationBox
import MeanScaling

/- Organize both placements with a fixed panel system and a fixed side length. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : Tariff E} {T : Pack E}
    {S : Type} {j m : ℕ} {x : Grid}

structure Layout (p : Tariff E) (T : Pack E) where
  d : Net p T
  r : ℕ
  H : ℕ
  wide : d.Wide r
  side : d.Enough r H
  ε : ℝ
  safe : d.Safe ε
  groups : Panels p (d.M * d.zone r H) (d.M * (4*r)) ε

theorem layout (s : Stage) {p : Tariff s.E} (hp : Least p) (T : Pack s.E) (U : Finset (Pack s.E)) :
    ∃ l : Layout p T, U ⊆ l.d.tests := by
  obtain ⟨d,e⟩ := net hp (fine s) T U
  obtain ⟨r,hr⟩ := d.wide
  obtain ⟨H,hH⟩ := Net.choose_side hr
  obtain ⟨ε,hε⟩ := d.safe
  obtain ⟨w⟩ := s.panels hp (d.M * d.zone r H) (d.M * (4*r)) hε.pos
  exact ⟨⟨d,r,H,hr,hH,ε,hε,w⟩,e⟩

namespace Layout

variable (l : Layout p T)

abbrev a := l.groups.a
abbrev centers := l.groups.coarse.points
abbrev labels := l.groups.labels
def anchor (j : ℕ) (x : Grid) := l.groups.coarse.take (l.d.loc j x)
def sample (j : ℕ) (x : Grid) := l.groups.fine.take (l.d.loc j x)
def radius (j : ℕ) := l.d.zone l.r l.H * j

def Ready (q : Tariff E) : Prop :=
  l.d.Stable q l.centers 1 l.ε ∧
  l.d.Stable q l.groups.fine.points l.a l.ε ∧
  ∀ c ∈ l.centers, q.width (l.labels c) ≤ l.ε/2

omit [NormedSpace ℝ E] in
lemma nearby : ∀ᶠ q in around p, l.Ready q := by
  have k : ∀ᶠ q in around p, ∀ c ∈ l.centers, q.width (l.labels c) ≤ l.ε/2 := by
    apply (eventually_all_finset _).mpr
    intro c _
    filter_upwards [around_width p (l.labels c) (by have := l.safe.pos; positivity :
      0 < l.ε/4)] with q h
    exact h.trans (by linarith only [l.groups.charge c])
  exact (l.d.stable l.groups.coarse.live l.safe.pos one_pos).and
    ((l.d.stable l.groups.fine.live l.safe.pos l.groups.pos).and k)

lemma in_range (hj : 0 < j) (hx : size x ≤ l.radius j) :
    ‖l.d.loc j x‖ ≤ l.d.M * l.d.zone l.r l.H := by
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (j:ℝ))).mp
  apply (l.d.loc_norm hj _).trans
  unfold radius at hx
  linarith only [mul_le_mul_of_nonneg_left hx l.d.positive.le]
end Layout


end
end Ledger.Smooth
