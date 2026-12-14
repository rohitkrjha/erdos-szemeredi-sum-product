import CoarseChart

/- The displacement estimates used by all local tests. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Smooth.Net
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}
variable {d : Net p T} {q : Tariff Grid} {R : ℝ}
variable {w : Tariff (Toss m (r*m) → Grid)}
    (h : Bary q (Toss m (r*m)) w)
    (hr : d.Wide r) (hm : 0 < m) (e : d.Chart q m R)

lemma rim_nonneg (d : Net p T) (r m : ℕ) : 0 ≤ d.rim m r := by
  have := d.positive
  unfold rim
  positivity

include e hm in
lemma Chart.step (x u : Grid) (hx : size x + d.rim m r ≤ R) (hu : size u ≤ d.M*m)
    (j : Toss m (r*m)) : q.gap (x+u+noise j) x ≤ d.cloud r := by
  have n := size_noise j
  push_cast at n
  have v : size (u + noise j) ≤ d.rim m r := by
    unfold rim
    linarith only [hu,n,size_add u (noise j)]
  rw [add_assoc]
  apply e.near hm _ _ (r:=r)
  · rw [add_sub_cancel_left]
    exact v
  · exact (size_add ..).trans ((add_le_add le_rfl v).trans hx)
  exact (le_add_of_nonneg_right (d.rim_nonneg r m)).trans hx

include e hm in
lemma Chart.moves (x u : Grid) (hx : size x + d.rim m r ≤ R) (hu : size u ≤ d.M)
    (j : Toss m (r*m)) :
    q.gap (move x u j) x ≤ d.cloud r ∧ q.gap (jump x u j) x ≤ d.cloud r := by
  have b : d.M ≤ d.M*m := le_mul_of_one_le_right d.positive.le (by exact_mod_cast hm)
  refine ⟨e.step hm x u hx (hu.trans b) j,?_⟩
  unfold jump
  split
  · apply e.step hm x (m • u) hx _ j
    rw [size_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right hu (by positivity)
  simpa using e.step hm x 0 hx (by simpa [size] using d.positive.le.trans b) j

include e in
lemma Chart.shift (x : Grid) (hx : size x + d.rim m r ≤ R) (W : Pack E) (hW : W ∈ d.tests)
    (j : Toss m (r*m)) :
    (q.pull (fun a => x + m • d.v a + noise j)).cost W ≤ (p.pull (d.F ∘ d.v)).cost W + d.δ/2 := by
  have b : size (x + noise j) + d.M*m ≤ R := by
    have n := size_noise j
    push_cast at n
    unfold rim at hx
    linarith only [hx,n,size_add x (noise j)]
  simp only [add_right_comm x (m • d.v _) (noise j)]
  exact e.long _ b _ hW


end
end Ledger.Smooth.Net
