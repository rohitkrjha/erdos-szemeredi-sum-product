import FiniteLatticeTests

/- Macroscopic tests and choice of the fixed smoothing scale. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}
variable {d : Net p T} {q : Tariff Grid} {R : ℝ}

namespace Net

def cloud (d : Net p T) (r : ℕ) := d.M * (d.M + 4*r) + 1
def rim (d : Net p T) (m r : ℕ) := (d.M + 4*r)*m

lemma positive (d : Net p T) : 0 < d.M := zero_lt_one.trans_le d.one
lemma cloud_pos (d : Net p T) (r : ℕ) : 0 < d.cloud r := by
  have := d.positive
  unfold cloud
  positivity

def Wide (d : Net p T) (r : ℕ) := 0 < r ∧ d.M*(4*d.M^2*d.cloud r/r^2) ≤ d.δ/2

lemma wide (d : Net p T) : ∃ r, d.Wide r := by
  have h := half_pos d.pos
  let C := d.M * (4*d.M^2*(d.M * (d.M+4)+1))
  obtain ⟨r,k⟩ := exists_nat_gt (max 1 (C / (d.δ/2)))
  have f := (le_max_left _ _).trans k.le
  have u : (0:ℝ) < r := zero_lt_one.trans_le f
  have b := (div_lt_iff₀ h).mp ((le_max_right ..).trans_lt k)
  have a := d.positive
  refine ⟨r,by exact_mod_cast u,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (r:ℝ)^2)]
  calc
    _ ≤ d.M*(4*d.M^2*((d.M * (d.M+4)+1)*r)) := by
      gcongr
      unfold cloud
      nlinarith only [f,mul_le_mul_of_nonneg_left f (sq_nonneg d.M)]
    _ = C*r := by unfold C; ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right b.le u.le]

structure Chart (d : Net p T) (q : Tariff Grid) (m : ℕ) (R : ℝ) : Prop where
  metric (x y : Grid) : size x ≤ R → size y ≤ R →
    |m * q.gap x y - dist (d.F x) (d.F y)| ≤ m
  long (x : Grid) : size x + d.M*m ≤ R → ∀ W ∈ d.tests,
    (q.pull (fun i => x + m • d.v i)).cost W ≤ (p.pull (d.F ∘ d.v)).cost W + d.δ/2

lemma Chart.near (e : d.Chart q m R) (hm : 0 < m)
    {x y : Grid} (hx : size x ≤ R) (hy : size y ≤ R) (b : size (x-y) ≤ d.rim m r) :
    q.gap x y ≤ d.cloud r := by
  have w := (abs_le.mp (e.metric x y hx hy)).2
  rw [dist_eq_norm,← map_sub] at w
  have a := (d.lip _).trans (mul_le_mul_of_nonneg_left b d.positive.le)
  unfold rim at a
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < m)).mp
  unfold cloud
  linarith only [a,w]
end Net


end
end Ledger.Smooth
