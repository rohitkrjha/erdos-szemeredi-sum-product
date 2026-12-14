import WidthAlongSegment
import SumOfPositions

/- The eight subset sums of three oriented triangle edges are differences of two vertices. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Nonempty I] {p q : Tariff E} {t : ℝ}
variable {A B D : Finset E} {a b c v : E}

def stepSet (A : Finset E) (v : E) := A ∪ slide A v

omit [NormedSpace ℝ E] in
lemma stepSet.mem {z : E} (e : z ∈ stepSet A v) : z ∈ A ∨ ∃ t ∈ A, t+v=z := by
  simpa only [stepSet,slide,Finset.mem_union,Finset.mem_image] using e

omit [NormedSpace ℝ E] in
lemma stepSet.live (h : A.Nonempty) (v : E) : (stepSet A v).Nonempty :=
  h.mono Finset.subset_union_left

def corners (a b c : E) := stepSet (stepSet (stepSet {0} (a-b)) (b-c)) (c-a)

omit [NormedSpace ℝ E] in
lemma corners.sums (a b c : E) (z : E) (e : z ∈ corners a b c) :
    ∃ x ∈ ({a,b,c} : Finset E), ∃ y ∈ ({-a,-b,-c} : Finset E), z = x+y := by
  rcases stepSet.mem e with e₁|⟨_,e₁,rfl⟩ <;>
    rcases stepSet.mem e₁ with e₂|⟨_,e₂,rfl⟩ <;>
    rcases stepSet.mem e₂ with e₃|⟨_,e₃,rfl⟩ <;>
    obtain rfl := Finset.mem_singleton.mp e₃
  · exact ⟨a,by simp,-a,by simp,by abel⟩
  · exact ⟨a,by simp,-b,by simp,by abel⟩
  · exact ⟨b,by simp,-c,by simp,by abel⟩
  · exact ⟨a,by simp,-c,by simp,by abel⟩
  · exact ⟨c,by simp,-a,by simp,by abel⟩
  · exact ⟨c,by simp,-b,by simp,by abel⟩
  · exact ⟨b,by simp,-a,by simp,by abel⟩
  · exact ⟨a,by simp,-a,by simp,by abel⟩

lemma Least.opposite (h : Least p) (k : Increment p) (a b c : E) :
    dist a b + dist b c + dist c a ≤ p.width {a,b,c} + p.width {-a,-b,-c} := by
  have u := Finset.singleton_nonempty (0 : E)
  have v := stepSet.live u (a-b)
  have w := stepSet.live v (b-c)
  apply le_trans _ (h.sum_width (stepSet.live w (c-a)) (corners.sums a b c))
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm]
  have l := h.metric.add_segment k u (a-b)
  have m := h.metric.add_segment k v (b-c)
  have n := h.metric.add_segment k w (c-a)
  rw [p.width_one] at l
  unfold stepSet
  unfold stepSet at m n
  linarith only [l,m,n]


end
end Ledger
