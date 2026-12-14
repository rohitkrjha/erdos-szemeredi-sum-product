import EmpiricalCoupling
import SymmetricMeans
import SecondDifferences

/- Uniform comparison between a single step and the list with one long step in every m entries. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C : ℝ}
variable {f : Grid → ℝ} {x v : Grid}
variable {S I : Type} {p : Tariff S} {g : Grid → S}
    {q : Tariff (Toss m (r*m) → S)}
    (h : Bary p (Toss m (r*m)) q) (hr : 0 < r) (hm : 0 < m)

def blurred (m r : ℕ) (g : Grid → S) (x : Grid) (t : Toss m (r*m)) := g (x + noise t)
def trial (m r : ℕ) (g : Grid → S) (x v : Grid) := g ∘ (jump (m:=m) (r:=r*m) x v)

lemma discrepancy (l : ∀ y, |f y| ≤ B) (hb : 0 ≤ B) (hm : 0 < m) (r : ℕ) (x v : Grid) :
    (∑ i : Toss m r, f (move x v i)) - ∑ i : Toss m r, f (jump x v i) ≤
      m*(m*(size v * (r * (2 * (size v * (r * (2*B))))))) := by
  have b := size_nn v
  have a := long_step (second l r v) (by positivity) x m
  rw [move_sum,jump_sum _ _ _ _ hm]
  linarith only [(abs_le.mp a).2]

include h hr hm in
lemma couple (o : S) (x v : Grid) (hb : 0 ≤ B)
    (l : ∀ i : Toss m (r*m), p.gap (g (move x v i)) o ≤ B)
    (t : ∀ i : Toss m (r*m), p.gap (g (jump x v i)) o ≤ B) :
    m * q.gap (blurred m r g (x+v)) (trial m r g x v) ≤ 4*(size v)^2*B/r^2 := by
  obtain ⟨φ,hφ,e⟩ := dual_match h g (move x v) (jump x v) o
  let F := fun z => if |φ z| ≤ B then φ z else 0
  have hf (z : Grid) : |F z| ≤ B := by
    unfold F
    split
    · assumption
    simpa using hb
  have a (i : Toss m (r*m)) : φ (move x v i) = F (move x v i) :=
    by simp [F,hφ,l i]
  have b (i : Toss m (r*m)) : φ (jump x v i) = F (jump x v i) :=
    by simp [F,hφ,t i]
  simp only [a,b] at e
  have k := e.trans (discrepancy hf hb hm (r*m) x v)
  rw [card] at k
  push_cast at k
  apply (le_div_iff₀ (by positivity : 0 < (r:ℝ)^2)).mpr
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (m:ℝ)^4*r^2)).mp
  change _ * ((m:ℝ) * q.gap (g ∘ move x v) (g ∘ jump x v) * r^2) ≤ _
  linarith only [k]


end
end Ledger.Smooth
