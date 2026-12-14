import FullPlane

/- Every parallel shift preserves point-to-point distances. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Flat
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {L V k : ℝ} {p : Tariff XY} {x y t s : ℝ}

lemma middle (x y : ℝ) :
    |x-(x+y)/2| = |x-y|/2 ∧ |(x+y)/2-y| = |x-y|/2 := by
  rw [show x-(x+y)/2 = (x-y)/2 by ring,show (x+y)/2-y=(x-y)/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact ⟨rfl,rfl⟩

variable (h : Flat p L V k)
include h

lemma upper (x y t s : ℝ) : p.gap (x,t) (y,s) ≤ |x-y| * L + |t-s| * V := by
  simpa only [h.horizontal,h.vertical] using p.gap_triangle (x,t) (y,t) (y,s)

lemma right (x y t : ℝ) : p.Mid (x,t) (y,t) ((x+y)/2,t) := by
  simp only [Tariff.Mid,h.horizontal,(middle x y).1,(middle x y).2]
  constructor <;> ring

lemma up (x t s : ℝ) : p.Mid (x,t) (x,s) (x,(t+s)/2) := by
  simp only [Tariff.Mid,h.vertical,(middle t s).1,(middle t s).2]
  constructor <;> ring

lemma shift_x (x y t s a : ℝ) : p.gap (x+a,t) (y+a,s) = p.gap (x,t) (y,s) := by
  let G : ℝ → ℝ := fun r => p.gap (x+r,t) (y+r,s)
  have b (r : ℝ) : G r ≤ |x-y| * L + |t-s| * V := by
    simpa only [G,add_sub_add_right_eq_sub] using h.upper (x+r) (y+r) t s
  have m (r u : ℝ) : G ((r+u)/2) ≤ (G r + G u)/2 := by
    unfold G
    rw [show x+(r+u)/2 = (x+r+(x+u))/2 by ring,show y+(r+u)/2 = (y+r+(y+u))/2 by ring]
    exact (h.right _ _ _).joint (h.right _ _ _)
  simpa [G] using bounded_line b m a 0

lemma shift_y (x y t s a : ℝ) : p.gap (x,t+a) (y,s+a) = p.gap (x,t) (y,s) := by
  let G : ℝ → ℝ := fun r => p.gap (x,t+r) (y,s+r)
  have b (r : ℝ) : G r ≤ |x-y| * L + |t-s| * V := by
    simpa only [G,add_sub_add_right_eq_sub] using h.upper x y (t+r) (s+r)
  have m (r u : ℝ) : G ((r+u)/2) ≤ (G r + G u)/2 := by
    unfold G
    rw [show t+(r+u)/2 = (t+r+(t+u))/2 by ring,show s+(r+u)/2 = (s+r+(s+u))/2 by ring]
    exact (h.up _ _ _).joint (h.up _ _ _)
  simpa [G] using bounded_line b m a 0

lemma translate (x y z : XY) : p.gap (x+z) (y+z) = p.gap x y := by
  change p.gap (x.1+z.1,x.2+z.2) (y.1+z.1,y.2+z.2) = _
  rw [h.shift_y,h.shift_x]


end
end Ledger.Flat
