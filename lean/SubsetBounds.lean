import SubsetWords
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/- Weighted bounds on integral masks. The base scale L controls
each unit of step beyond the first. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
namespace SubsetBounds
noncomputable section
open Classical Finset SubsetShift SubsetWords

variable {ι : Type} [DecidableEq ι] {L M n : ℕ} {g h : G ι ℤ}

structure Near (M L : ℕ) (g : G ι ℤ) : Prop where
  x : ∀ i, (g.x i).natAbs ≤ M
  z : ∀ I, (g.z I).natAbs ≤ M * L^I.card

omit [DecidableEq ι] in
lemma larger {M' L' : ℕ} (hg : Near M L g) (hm : M ≤ M') (hl : L ≤ L') :
    Near M' L' g :=
  ⟨fun i => (hg.x i).trans hm,
    fun I => (hg.z I).trans (Nat.mul_le_mul hm (Nat.pow_le_pow_left hl _))⟩

lemma letter (i : Option ι) {t : ℤ} (ht : t.natAbs ≤ M) : Near M L (move i t) := by
  cases i with
  | none =>
    constructor
    · simp [move,tr]
    · intro I
      by_cases h : I = ∅
      · simpa [move,tr,unit,h]
      simp [move,tr,unit,h]
  | some i =>
    constructor
    · intro j
      by_cases h : j = i
      · simpa [move,lin,unitX,h]
      simp [move,lin,unitX,h]
    · simp [move,lin]

omit [DecidableEq ι] in
lemma factor {x : ι → ℤ} (hx : ∀ i, (x i).natAbs ≤ L) (I : Finset ι) :
    (∏ i ∈ I, x i).natAbs ≤ L^I.card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [prod_insert hi,Int.natAbs_mul,card_insert_of_notMem hi,pow_succ']
    exact Nat.mul_le_mul (hx _) ih

lemma right (hg : Near L L g) (hh : Near M L h) (I : Finset ι) :
    (push g.x h.z I).natAbs ≤ 2^I.card * M * L^I.card := by
  unfold push
  refine (Int.natAbs_sum_le _ _).trans ?_
  rw [mul_assoc,← card_powerset]
  refine (sum_le_card_nsmul _ _ (M * L^I.card) ?_).trans (by simp)
  intro J hJ
  rw [Int.natAbs_mul]
  refine (Nat.mul_le_mul (hh.z J) (factor hg.x (I \ J))).trans ?_
  rw [mul_assoc,← pow_add,add_comm,card_sdiff_add_card_eq_card (mem_powerset.mp hJ)]

lemma left (hg : Near L L g) (hh : Near M L h) (hm : M ≤ L) (I : Finset ι) :
    (push h.x g.z I - g.z I).natAbs ≤ 2^I.card * M * L^I.card := by
  have he : push h.x g.z I - g.z I =
      ∑ J ∈ I.powerset.erase I, g.z J * ∏ i ∈ I \ J, h.x i := by
    rw [sum_erase_eq_sub (mem_powerset.mpr (Subset.refl I))]
    simp [push]
  rw [he]
  refine (Int.natAbs_sum_le _ _).trans ((sum_le_card_nsmul _ _ (M*L^I.card) ?_).trans ?_)
  · intro J hJ
    obtain ⟨hne,hJ⟩ := mem_erase.mp hJ
    have hj := mem_powerset.mp hJ
    obtain ⟨a,ha⟩ := sdiff_nonempty.mpr
      (show ¬ I ⊆ J from fun h => hne (Subset.antisymm hj h))
    have ec : ((I \ J).erase a).card + 1 + J.card = I.card := by
      rw [card_erase_add_one ha,card_sdiff_add_card_eq_card hj]
    rw [← mul_prod_erase _ _ ha,Int.natAbs_mul,Int.natAbs_mul]
    refine (Nat.mul_le_mul (hg.z J) (Nat.mul_le_mul (hh.x a)
      (factor (larger hh hm le_rfl).x _))).trans ?_
    rw [← ec,pow_add,pow_succ]
    exact le_of_eq (by ring)
  · have he' : #(I.powerset.erase I) ≤ 2^I.card := by simp
    rw [mul_assoc]
    simpa using Nat.mul_le_mul_right (M*L^I.card) he'

lemma next {k : ℕ} (hg : Near (k*L) (k*L) g)
    (i : Option ι) {t : ℤ} (ht : t.natAbs ≤ L) :
    Near ((k+1)*L) ((k+1)*L) (g * move i t) := by
  rw [add_mul,one_mul]
  have up : k*L ≤ k*L+L := Nat.le_add_right _ _
  constructor
  · intro j
    rw [mul_x,Pi.add_apply]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hg.x j) ((letter (L:=L) i ht).x j))
  intro I
  cases i with
  | some i =>
    simpa [mul_z,move,lin] using (larger hg up up).z I
  | none =>
    rw [mul_z,Pi.add_apply]
    have hp : push g.x (move (none : Option ι) t).z I = t * ∏ j ∈ I, g.x j := by
      simp [move,tr]
    rw [hp]
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul]
    refine (Nat.add_le_add (hg.z I) (Nat.mul_le_mul ht (factor hg.x I))).trans ?_
    rw [← add_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up _)

lemma path_bound {F : ℕ → G ι ℤ} (h0 : F 0 = 1)
    (h : ∀ k, ∃ (i : Option ι) (t : ℤ), t.natAbs ≤ L ∧ F (k+1) = F k * move i t) :
    ∀ k, Near (k*L) (k*L) (F k) := by
  intro k
  induction k with
  | zero => rw [h0]; constructor <;> simp
  | succ k ih =>
    obtain ⟨i,t,ht,e⟩ := h k
    rw [e]
    exact next ih i ht

def loss (ι : Type) [Fintype ι] := 2^(Fintype.card ι)+2^(Fintype.card ι)
variable [Fintype ι]
lemma one_le_loss (ι : Type) [Fintype ι] : 1 ≤ loss ι :=
    (Nat.one_le_pow _ _ (by decide)).trans (Nat.le_add_right _ _)

lemma conjugate (hg : Near L L g) (hh : Near M L h) (hm : M ≤ L) :
    Near (loss ι * M) L (g*h*g⁻¹) := by
  let k := g*h*g⁻¹
  have he : k*g = g*h := by simp [k]
  have hx : k.x = h.x := by simp [k,add_comm g.x h.x]
  constructor
  · intro i
    change (k.x i).natAbs ≤ _
    rw [hx]
    exact (hh.x _).trans (Nat.le_mul_of_pos_left _ (one_le_loss ι))
  intro I
  have hz := congrArg (fun f : G ι ℤ => f.z I) he
  simp only [mul_z,Pi.add_apply,hx] at hz
  change (k.z I).natAbs ≤ _
  rw [show k.z I = push g.x h.z I - (push h.x g.z I - g.z I) by omega]
  refine (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add (right hg hh I)
    (left hg hh hm I)).trans ?_)
  rw [← add_mul,← add_mul]
  have hc := Nat.pow_le_pow_right (by decide : 0 < 2) (card_le_univ I)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add hc hc))

end
end SubsetBounds
