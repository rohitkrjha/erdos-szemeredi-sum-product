import LatticeSweeps

/- A second box average turns the variation error into a second difference. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C : ℝ}
variable {f : Grid → ℝ} {x v : Grid}

lemma diff (r : ℕ) (f : Grid → ℝ) (x v : Grid) :
    sweep r f (x+v) - sweep r f x = sweep r (fun y => f (y+v)-f y) x := by
  simp only [sweep,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [add_right_comm x v]

lemma second (h : ∀ y, |f y| ≤ B) (r : ℕ) (v x : Grid) :
    |(sweep r (sweep r f) (x+v+v) - sweep r (sweep r f) (x+v)) -
       (sweep r (sweep r f) (x+v) - sweep r (sweep r f) x)| ≤
        size v * (r * (2 * (size v * (r * (2*B))))) := by
  rw [diff _ _ (x+v) v,diff _ (sweep r f) x v]
  exact first (fun y => first h r y v) _ _ _

abbrev Toss (m r : ℕ) := Fin m × Box r × Box r
def noise (t : Toss m r) := atGrid t.2.1 + atGrid t.2.2
def move (x v : Grid) (t : Toss m r) := x + v + noise t
def jump (x v : Grid) (t : Toss m r) :=
  if t.1.val = 0 then x + m • v + noise t else x + noise t

lemma card (m r : ℕ) : Fintype.card (Toss m r) = m * (r*r*(r*r)) := by
  simp [Toss,Box]

lemma move_sum (m r : ℕ) (f : Grid → ℝ) (x v : Grid) :
    (∑ i : Toss m r, f (move x v i)) = m * sweep r (sweep r f) (x+v) := by
  rw [Fintype.sum_prod_type]
  simp only [move,noise,sweep,Fintype.sum_prod_type,add_assoc,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma jump_sum (r : ℕ) (f : Grid → ℝ) (x v : Grid) (hm : 0 < m) :
    (∑ i : Toss m r, f (jump x v i)) = sweep r (sweep r f) (x + m • v)
      + (m-1:ℝ)*sweep r (sweep r f) x := by
  obtain _|m := m
  · omega
  rw [Fintype.sum_prod_type,Fin.sum_univ_succ]
  simp [jump,noise,sweep,Fintype.sum_prod_type,add_assoc]


end
end Ledger.Smooth
