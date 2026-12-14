import DoubleDistances

/- Pointwise minimality makes doubling exact. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {L V k : ℝ} {p : Tariff XY} {x y t s : ℝ}
variable {a b z : XY}

structure Balanced (p : Tariff XY) (L V k : ℝ) : Prop extends Flat p L V k where
  double (a b : XY) : p.gap (a+a) (b+b) = 2*p.gap a b

lemma Flat.balance (h : Flat p L V k) : ∃ q, Balanced q L V k := by
  let c (q : Tariff XY) (j : XY × XY) := q.gap j.1 j.2
  obtain ⟨q,hq,_,low⟩ := (Flat.family L V k).minimize c (fun u j => u.gap j.1 j.2) h
  refine ⟨q,⟨hq,?_⟩⟩
  intro a b
  have e := low _ hq.doubled (fun j => hq.shorter j.1 j.2) (a,b)
  have g : q.gap a b = (Flat.twice q).gap a b := le_antisymm e (hq.shorter _ _)
  rw [Flat.twice_at] at g
  linarith only [g]

namespace Balanced
variable (h : Balanced p L V k)
include h

lemma sub (a b : XY) : p.gap a b = p.gap (a-b) 0 := by
  rw [← h.translate a b (-b),← sub_eq_add_neg,add_neg_cancel]

lemma half (a b : XY) : p.gap ((1/2 : ℝ) • a) ((1/2 : ℝ) • b) = p.gap a b / 2 := by
  have m (u : XY) : (1/2 : ℝ) • u + (1/2 : ℝ) • u = u := by
    rw [← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0),mul_comm,← h.double,m,m]

lemma middle (a b : XY) : p.Mid a b ((1/2 : ℝ) • (a+b)) := by
  set u := (1/2 : ℝ) • (a+b)
  have e : u+u = a+b := by
    rw [← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  have l := h.double a u
  have r := h.double u b
  rw [e,add_comm a b,h.translate] at l
  rw [e,h.translate] at r
  constructor <;> linarith only [l,r]
end Balanced


end
end Ledger
