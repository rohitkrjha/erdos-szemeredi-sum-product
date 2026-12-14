import CrossingProof.Mentioned

/- Chapter 8. §8.7. A bounded list of binary destinations and signed amounts. A query adds just the entries matching the requested coordinate, including repeated postings of both signs. -/
set_option autoImplicit false
set_option maxHeartbeats 1770000
noncomputable section
open Classical
namespace SumProductProof.Second

open Soup Codec
variable {s : Scale}

abbrev wide (s : Scale) := s.B 310000
abbrev readCost (s : Scale) := s.B 1000000
variable {σ C I : Type} {D : Signals σ} {c : Codec C}

structure Visible (s : Scale) (c : Codec C) (D : Signals σ)
    (d : σ → I → C) (a : σ → I → ℤ) : Prop where
  number : Nat.card I ≤ listCap s
  dst : ∀ i, c.Easy (smallArity s) D (readCost s) (fun t => d t i)
  amt : ∀ i, Digits (smallArity s) D (readCost s) (fun t => a t i)
  small : ∀ t i, (a t i).natAbs ≤ 2^(width s)

namespace Visible
variable [s.Ample] [Fintype I] {d : σ → I → C} {a : σ → I → ℤ} (h : Visible s c D d a)
include h
lemma bound (t : σ) (x : C) : (net (d t) (a t) x).natAbs ≤ 2^(wide s) := by
  refine (net_bound _ _ _ (h.small t)).trans ((Nat.mul_le_mul_right _ h.number).trans ?_)
  rw [listCap,s.B_eq,← pow_add]
  have q : listDegree*s.T ≤ s.B 2 := s.local_small (by decide)
  unfold width
  exact Nat.pow_le_pow_right (by decide) (by polycost s)

lemma access (short : c.len ≤ shortWidth s) {x : σ → C}
    (u : c.Easy (smallArity s) D (readCost s) x) :
    Digits (smallArity s) D (s.B (10^16)) (fun t => net (d t) (a t) (x t)) := by
  have r (i) := Digits.ite (u.eq (h.dst i)) (h.amt i) (.const (k:=0) 0)
  have eq (t) : (∑ i, if x t = d t i then a t i else (0:ℤ)) = net (d t) (a t) (x t) := by
    rw [net,Finset.sum_apply]
    rfl
  refine ((Digits.sum Finset.univ (fun i _ => r i) (wide s)
    (fun t => by rw [eq]; exact h.bound _ _)).congr eq).mono ?_
  rw [Finset.card_univ,← Nat.card_eq_fintype_card]
  have n := h.number
  unfold listCap at n
  unfold shortWidth at short
  unfold readCost wide
  polycost s
end Visible

end SumProductProof.Second

end

