import CrossingProof.RippleShift

/- Chapter 8. §8.5. Each shift layer is an involution. Trace a record forward through all the high-to-low switches and identify precisely the source of the final record at each position. -/
set_option autoImplicit false
set_option maxHeartbeats 1460000
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec Bitonic
variable {s : Scale} {α σ : Type} {b h k w l : ℕ} {D : Signals σ}

namespace Ripple
def swap (j : Fin b) (i : Pos b) : Pos b :=
  if carry i.val j.val then flip j i else i

lemma carry_flip (j : Fin b) (i : Pos b) : carry (flip j i).val j.val ↔ carry i.val j.val := by
  unfold carry
  refine forall_congr' fun a => imp_congr_right fun ha => ?_
  simp [flip_bit,ha.ne']

lemma swap_twice (j : Fin b) (i : Pos b) : swap j (swap j i) = i := by
  by_cases e : carry i.val j.val
  · simp [swap,carry_flip,e]
  · simp [swap,e]

lemma send_carry (t : Fin b) (i : Pos b) : carry (send t.val i).val t.rev.val ↔
    carry i.val t.rev.val := by
  unfold carry
  refine forall_congr' fun a => imp_congr_right fun ha => ?_
  simp [send_bit _ _ (ha.trans t.rev.isLt),show ¬b ≤ t.val+a by rw [Fin.val_rev] at ha; omega]

lemma send_step (t : Fin b) (i : Pos b) :
    send (t.val+1) i = swap t.rev (send t.val i) := by
  have r := Fin.val_rev t
  unfold swap
  rw [send_carry]
  apply pos_ext
  intro j e
  by_cases z : j = t.rev.val
  · subst j
    by_cases h : carry i.val t.rev.val <;>
      simp [-Fin.val_rev,h,flip_bit,send_bit _ _ t.rev.isLt,show b ≤ t.val + 1 + t.rev.val by omega,
        show ¬ b ≤ t.val + t.rev.val by omega]
  have q : (b ≤ t.val+1+j) ↔ (b ≤ t.val+j) := by omega
  split <;> simp [-Fin.val_rev,flip_bit,send_bit _ _ e,Ne.symm z,q]

def history (x : Block b α) : Fin (b+1) → Block b α :=
  Fin.induction x (fun t y i => y (swap t.rev i))

lemma history_step (x : Block b α) (t : Fin b) (i : Pos b) :
    history x t.succ i = history x t.castSucc (swap t.rev i) := by
  simp [history]

lemma follow (x : Block b α) (t : Fin (b+1)) (i : Pos b) :
    history x t (send t.val i) = x i := by
  induction t using Fin.induction with
  | zero => simp [send_zero,history]
  | succ t ih =>
    rw [history_step,Fin.val_succ,send_step,swap_twice]
    exact ih
end Ripple

open Ripple

def shift (b : ℕ) (α : Type) : Net b α where
  depth := b
  axis := Fin.rev
  upd t i x y := if carry i.val t.rev.val then y else x
  run := history
  start x := by simp [history]
  step x t i := by
    rw [history_step,swap]
    split <;> rfl

lemma shift_depth (b : ℕ) (α : Type) : (shift b α).depth = b := rfl
lemma shift_output (x : Block b α) (i : Pos b) :
    (shift b α).output x i = x (prev i) := by
  have e := follow x (Fin.last b) (prev i)
  rw [Fin.val_last,send_last] at e
  exact e

end SumProductProof.Host

end

