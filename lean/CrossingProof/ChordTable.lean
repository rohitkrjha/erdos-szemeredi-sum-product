import CrossingProof.Rectangles
import CrossingProof.CutIndex
import CrossingProof.SliceValues

/- Chapter 8. §8.2. Bounds on the sum and on the energy of a polygon with at most four w-bit labels at each site. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

open Crossing
variable {X Y : Space} {N w s : ℕ} {e : Edge N}

lemma potential_le (e : Edge N) : potential e ≤ N*N :=
  Nat.mul_le_mul ((Nat.sub_le ..).trans e.lt.le) (Nat.sub_le ..)

lemma width_at (W : Web N X) (e : Edge N) : W.d e ≤ W.cost (inc e.src) := by
  have h : 0 < inc e.src e := by simp [inc,hit]
  exact (Nat.le_mul_of_pos_right _ h).trans (Finset.single_le_sum (s:=Finset.univ)
    (f:=fun x => W.d x * inc e.src x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))

lemma energy_le (W : Web N X) {d : ℕ} (h : ∀ i, W.cost (inc i) ≤ d) :
    W.cost potential ≤ (N*N)*(d*(N*N)) := by
  apply le_trans (Finset.sum_le_card_nsmul _ _ (d*(N*N)) ?_)
  · rw [smul_eq_mul,Finset.card_univ]
    exact Nat.mul_le_mul_right _ card_edge
  exact fun e _ => Nat.mul_le_mul ((width_at W e).trans (h e.src)) (potential_le e)

structure Polygon (N w s : ℕ) where
  Ω : Space
  web : Web N (Joint w s Ω)
  g : (Joint w s Ω).el → ℤ
  sep : Separable g

namespace Polygon

def eval (P : Polygon N w s) (x : Bdy w s) :=
  ∑ y : P.Ω.el, if P.web.Ok (x,y) then P.g (x,y) else 0

def energy (P : Polygon N w s) := P.web.cost potential

structure Small (P : Polygon N w s) (C : ℕ) : Prop where
  card : Fintype.card P.Ω.el ≤ 2^(C*w)
  weight : ∀ x, |P.g x| ≤ 2^(C*w)
  load : ∀ i, P.web.cost (inc i) ≤ 4*w

variable {P : Polygon N w s} {C : ℕ}

lemma Small.sum_bound (h : P.Small C) (p : P.Ω.el → Prop) [DecidablePred p] (x : Bdy w s) :
    |∑ y, if p y then P.g (x,y) else 0| ≤ 2^(2*C*w) := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply le_trans (Finset.sum_le_card_nsmul _ _ ((2:ℤ)^(C*w)) ?_)
  · rw [Finset.card_univ,nsmul_eq_mul,two_mul C,add_mul,pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.card) (by positivity)
  intro y _
  split
  · exact h.weight _
  rw [abs_zero];positivity

lemma Small.eval_bound (h : P.Small C) (x : Bdy w s) : |P.eval x| ≤ 2^(2*C*w) :=
  h.sum_bound (fun y => P.web.Ok (x,y)) x

lemma Small.cut (h : P.Small C) {k a b : ℕ}
    (hk : (N*N)*k ≤ w) (g : Allowed (P.web.Fat k) a b) :
    Fintype.card (P.web.Tag (band a b)) ≤ 2^(9*w) := by
  rw [Web.card_tag]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  apply (thin_cut_bound _ g).trans
  have := h.load a
  have := h.load b
  omega
end Polygon

end SumProductProof.Patch

end

