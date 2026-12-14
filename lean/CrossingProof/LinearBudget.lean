import CrossingProof.PartitionCost
import CrossingProof.ScaleLogs

/- Chapter 8. §8.6. At grade n the allowed bit width is B(20100+n). The total circuit budget grows by a factor determined by that width. At grade 46 it is still below ℓ^95. -/
set_option autoImplicit false
set_option maxHeartbeats 1420000
noncomputable section
open Classical
namespace SumProductProof.Separator.Fast

open SumProductProof.Graded
variable (s : Scale) [s.Ample]
def width (n : ℕ) := 20100+n
def budget (n : ℕ) := 20100 + n*(20110+n)

def schedule (w : ℕ) : Budget where
  w := w
  fuel n := s.B (budget n)
  span n := s.B (width n)
  big n := (s.base_size (by decide)).trans (s.B_mono (by unfold budget; omega))
  same := rfl
  thin n := s.B_mono (by unfold width budget; nlinarith)
  step n := by
    rw [mul_comm]
    exact Scale.Bprod (i:=width n) (j:=1) le_rfl s.two_B
  grow n := by
    have e := s.base_size (show 64 ≤ 10^100 by decide)
    have a : 64*s.B (width n) ≤ s.B (1+width n) := Scale.Bprod e le_rfl
    have b : 64*s.B (budget n) ≤ s.B (1+budget n) := Scale.Bprod e le_rfl
    exact (Scale.Bprod a b).trans_lt (s.B_strictMono (by unfold budget width; nlinarith))

lemma top_cost (w : ℕ) : (schedule s w).fuel 46 ≤ s.B 950000 :=
  s.B_mono (show budget 46 ≤ 950000 by decide)

lemma label_cost (w : ℕ) : (schedule s w).fuel 9 ≤ s.B 202000 :=
  s.B_mono (show budget 9 ≤ 202000 by decide)

end SumProductProof.Separator.Fast

end

