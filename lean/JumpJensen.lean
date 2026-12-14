import MeanBounds
import LongStepCoupling

/- A single long move on one row out of m. -/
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

lemma trial_bound [Nonempty I] (x : Grid) (v : I → Grid) (A : Menu I)
    (l : ∀ t : Toss m (r*m), p.pull (fun i => g (x + m • v i + noise t)) A ≤ C)
    (hh : Bary p (Toss m (r*m)) q) (hr : 0 < r) (hm : 0 < m) :
    m * q.pull (trial m r g x ∘ v) A ≤ C := by
  have a := hh.jensen (trial m r g x ∘ v) A
  have b : ∀ t : Toss m (r*m), p.pull (fun i => trial m r g x (v i) t) A ≤
      if t.1.val = 0 then C else 0 := by
    intro t
    split
    · rename_i e
      simpa only [trial,Function.comp_apply,jump,e,ite_true] using l t
    · rename_i e
      simp only [trial,Function.comp_apply,jump,e,ite_false]
      exact (p.constant (g (x + noise t)) A).le
  have k := a.trans (Finset.sum_le_sum (s:=Finset.univ) fun i _ => b i)
  rw [card,Fintype.sum_prod_type] at k
  obtain _|m := m
  · omega
  rw [Fin.sum_univ_succ] at k
  simp [Box] at k
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < ((r:ℝ)*(m+1))^4)).mp
  simp only [Nat.cast_add,Nat.cast_one,Tariff.pull_at]
  linarith only [k]


end
end Ledger.Smooth
