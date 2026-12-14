import SubsetBox
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/- A discrete path. The interpolation apertures are reciprocal
integers, so a common multiple suffices for all sample lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
namespace DyadicPlan
noncomputable section
open Classical Finset SubsetShift SubsetWords SubsetBounds SubsetBox

variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {r k h j c q : ℕ}
def unitSize (r k : ℕ) := r * 4^k
def window (k h : ℕ) := min k (h-1-k)
def divisor (r k h : ℕ) := 2^(r+window k h)
def width (ι : Type) [Fintype ι] := Fintype.card ι + 10
def turns (ι : Type) [Fintype ι] := 3 * width ι
def jump (r k : ℕ) := 2^(2 * unitSize r k)
def side (ι : Type) [Fintype ι] (r k j : ℕ) :=
  (jump r k)^(width ι + j)
def price (ι : Type) [Fintype ι] (c : ℕ) :=
  loss ι * (loss ι * c * (SubsetWords.length ι + 1)^Fintype.card ι)
def nodes (c r k h : ℕ) := c * divisor r k h ^ 2

lemma big (hr : 0 < r) (k : ℕ) : r+k ≤ unitSize r k := by
  induction k with
  | zero => simp [unitSize]
  | succ k ih =>
    rw [unitSize,pow_succ,← mul_assoc]
    unfold unitSize at ih
    omega

lemma gap (hr : 0 < r) (k h : ℕ) : divisor r k h ≤ 2^unitSize r k := by
  exact Nat.pow_le_pow_right (by decide)
    ((Nat.add_le_add_left (min_le_left ..) r).trans (big hr _))

lemma divides (r : ℕ) (hk : k < h) : divisor r k h ∣ 2^(r+h) :=
  pow_dvd_pow _ (Nat.add_le_add_left ((min_le_left ..).trans hk.le) _)

lemma positive (r k h : ℕ) : 0 < divisor r k h := pow_pos (by decide) _

lemma side_next (ι : Type) [Fintype ι] (r k j : ℕ) :
    side ι r k (j+1) = jump r k * side ι r k j := by
  simp only [side,← add_assoc,pow_succ']

lemma side_cycle (ι : Type) [Fintype ι] (r k : ℕ) :
    side ι r k (turns ι) = side ι r (k+1) 0 := by
  unfold side jump unitSize turns
  rw [← pow_mul,← pow_mul,pow_succ]
  congr 1
  ring

lemma side_pos (ι : Type) [Fintype ι] (r k j : ℕ) : 0 < side ι r k j :=
  pow_pos (pow_pos (by decide) _) _

lemma doubling (h : ℕ) : (∑ i ∈ range h, 2^i) + 1 = 2^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ,pow_succ]
    omega

lemma clearance (h : ℕ) :
    (∑ k ∈ range h, 2^(h - window k h)) ≤ 4 * 2^h := by
  have hr : (∑ i ∈ range h, 2^(h-1-i)) = ∑ i ∈ range h, 2^i :=
    by
      refine sum_bij' (fun i _ => h-1-i) (fun i _ => h-1-i) ?_ ?_ ?_ ?_ ?_
      all_goals simp only [mem_range]; intros; first | trivial | omega
  calc
    _ ≤ ∑ k ∈ range h, (2*2^k + 2*2^(h-1-k)) := by
      apply sum_le_sum
      intro k hk
      rw [mem_range] at hk
      unfold window
      rcases le_total k (h-1-k) with hl|hl
      · rw [min_eq_left hl,show h-k = h-1-k+1 by omega,pow_succ']
        exact Nat.le_add_left _ _
      · rw [min_eq_right hl,show h-(h-1-k) = k+1 by omega,pow_succ']
        exact Nat.le_add_right _ _
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,hr]
      have := doubling h
      omega

lemma total (r h : ℕ) :
    (∑ k ∈ range h, divisor r k h * unitSize r k) ≤ 2^r * unitSize r h := by
  calc
    _ ≤ ∑ k ∈ range h, (2^r*r*2^h) * 2^k := by
      apply sum_le_sum
      intro k hk
      rw [mem_range] at hk
      have he : 2^window k h * (4:ℕ)^k ≤ 2^h * 2^k := by
        rw [show (4:ℕ)=2^2 by decide,← pow_mul,← pow_add,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by unfold window; omega)
      rw [divisor,unitSize,pow_add]
      exact (le_of_eq (by ring : _ = 2^r*r*(2^window k h*4^k))).trans
        ((Nat.mul_le_mul_left _ he).trans_eq (by ring))
    _ ≤ _ := by
      rw [← mul_sum]
      have hv : (∑ i ∈ range h, 2^i) ≤ 2^h := by have := doubling h; omega
      refine (Nat.mul_le_mul_left _ hv).trans_eq ?_
      rw [unitSize,show (4:ℕ)^h = 2^h*2^h by rw [←mul_pow]; rfl]
      ring

lemma room (hr : 0 < r) (k h : ℕ) : 2^r * divisor r k h ≤ jump r k := by
  have h1 : r ≤ unitSize r k := (Nat.le_add_right _ _).trans (big hr k)
  refine (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) h1) (gap hr k h)).trans_eq ?_
  rw [jump,two_mul,pow_add]

lemma room' (hr : 0 < r) (k h : ℕ) : divisor r k h ^ 2 ≤ jump r k := by
  rw [jump,two_mul,pow_add,sq]
  exact Nat.mul_le_mul (gap hr k h) (gap hr k h)

lemma min_side (ι : Type) [Fintype ι] (r k j : ℕ) :
    jump r k ^ (Fintype.card ι+2) ≤ side ι r k j :=
  Nat.pow_le_pow_right (pow_pos (by decide) _) (by unfold width; omega)

omit [DecidableEq ι] in
lemma step_room (hr : 0 < r) (hc : price ι c ≤ 2^r) (k j h : ℕ) :
    radius ι (jump r k) (nodes c r k h) * divisor r k h ≤ side ι r k j := by
  refine le_trans ?_ (min_side ι _ _ _)
  rw [pow_add]
  have hq := Nat.mul_le_mul hc (Nat.le_refl (divisor r k h))
  have hj := hq.trans (room hr k h)
  have hv := Nat.mul_le_mul hj (room' hr k h)
  rw [← sq] at hv
  refine le_trans ?_ (Nat.mul_le_mul_left (jump r k ^ Fintype.card ι) hv)
  unfold radius price nodes
  rw [mul_pow]
  exact le_of_eq (by ring)

lemma jump_pos (r k : ℕ) : 0 < jump r k := pow_pos (by decide) _

lemma nodes_le (ι : Type) [Fintype ι] (hr : 0 < r) (hc : c ≤ 2^r) (k j h : ℕ) :
    nodes c r k h ≤ side ι r k j := by
  have ha := (Nat.le_add_right _ _).trans (big hr k)
  have hc' := hc.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (ha.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))))
  refine (Nat.mul_le_mul hc' (room' hr k h)).trans ?_
  change jump r k * jump r k ≤ _
  rw [← sq]
  exact (Nat.pow_le_pow_right (jump_pos _ _) (Nat.le_add_left 2 (Fintype.card ι))).trans
    (min_side ι _ _ _)

lemma enter (hr : 0 < r) (hc : loss ι ≤ 2^r) (h : ℕ) (x : Mask ι (side ι r k j)) :
    Fits (side ι r k (j+1)) 1 (divisor r k h) (fun g => point x*g) := by
  rw [side_next]
  apply from_small (Nat.le_mul_of_pos_left _ (jump_pos _ _))
  rw [one_mul,mul_right_comm]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hc).trans (room hr _ _))

theorem follow (hr : 0 < r) (hc : c ≤ 2^r) (ha : price ι c ≤ 2^r)
    (h : ℕ) (x : Mask ι (side ι r k (j+1))) :
    ∃ F : ℕ → G ι ℤ, F 0 = 1 ∧ F (SubsetWords.length ι) = point x ∧
    ∀ t < SubsetWords.length ι, ∃ (i : Option ι) (u : ℤ),
      u.natAbs ≤ side ι r k (j+1) ∧ F (t+1) = F t * move i u ∧
      ∀ p : ℕ, p < nodes c r k h →
        Fits (side ι r k j) 1 (divisor r k h) (fun g => g * (F t * move i (p:ℤ) * (F t)⁻¹)) := by
  obtain ⟨F,h0,h1,hs⟩ := path (side_pos ι _ _ _) x
  refine ⟨F,h0,h1,?_⟩
  intro t ht
  obtain ⟨i,u,hu,he⟩ := hs t
  refine ⟨i,u,hu,he,?_⟩
  intro p hp
  have hm := nodes_le ι hr hc k (j+1) h
  rw [side_next] at hm hs
  exact expanded_step (jump_pos _ _) hm (by rw [one_mul]; exact step_room hr ha _ _ _)
    h0 hs ht.le i (by simpa using hp.le)

end
end DyadicPlan
