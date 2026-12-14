import CrossingProof.Bits

/- Chapter 8. §8.2. Floor division and the cost of the signed digits. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

open Filter

lemma tendsto_div_const (D : ℕ) (hD : 0 < D) :
    Tendsto (fun w : ℕ => w/D) atTop atTop :=
  tendsto_atTop.2 fun n => (eventually_ge_atTop (n*D)).mono fun _ hw =>
    (Nat.le_div_iff_mul_le hD).mpr hw

lemma div_lower (w D : ℕ) (hD : 0 < D) (hw : D ≤ w) : w ≤ (2*D)*(w/D) := by
  have g := Nat.mul_le_mul_left D (Nat.div_pos hw hD)
  have f := Nat.mod_lt w hD
  have t := Nat.mod_add_div w D
  rw [mul_assoc]
  omega

lemma square_exp {n : ℕ} (hn : 4 ≤ n) : n*n ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ,Nat.succ_mul,Nat.mul_succ]
    have a := Nat.mul_le_mul_right n hn
    omega

lemma eventually_exp (a b D : ℕ) (hD : 0 < D) :
    ∀ᶠ w : ℕ in atTop, a*w+b ≤ 2^(w/D) := by
  filter_upwards [(tendsto_div_const D hD).eventually
    (eventually_ge_atTop (a*(2*D)+b+4)),eventually_ge_atTop D] with w bound hw
  have g : a*(2*D)+b+4 ≤ w/D := bound
  apply le_trans _ (square_exp (by omega))
  calc
    _ ≤ a*(2*D*(w/D))+b*(w/D) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (div_lower w D hD hw))
        (Nat.le_mul_of_pos_right _ (by omega))
    _ = (a*(2*D)+b)*(w/D) := by rw [add_mul,mul_assoc a]
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end SumProductProof.Patch

end

