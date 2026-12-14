import CrossingProof.PanelBudget
import CrossingProof.SmallCosts
import CrossingProof.ProfileData

/- Chapter 8. §8.4. The overhead estimates hold together for all large T. Keep the outer processor count separate when bounding the depth. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params

variable (p : Params) (m z t : ℕ) (s : Scale)
open Filter Scale

lemma dim_bound : ∀ᶠ s in large, dim s.T ≤ s.T^2 := by
  filter_upwards [large_T 5] with s a
  rw [pow_two]
  exact le_trans (show dim s.T ≤ 5*s.T by unfold dim; omega) (Nat.mul_le_mul_right _ a)

lemma width_slack (a b : ℕ) : ∀ᶠ s in large, a + b * width t s s.T ≤ s.B (t+22) := by
  filter_upwards [large_B (a+b)] with s h
  rw [width_end,show t+22 = 1+(t+21) by omega,s.B_add 1]
  apply le_trans _ (Nat.mul_le_mul_right _ h)
  rw [add_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (s.B_pos _)) _

lemma initial_slack : ∀ᶠ s in large, s.B m * 2^(s.B t) ≤ 2^(s.B (t+1)) := by
  filter_upwards [large_T m,pow_small 2] with s a b
  rw [s.B_eq m,← pow_add,s.B_add]
  have h : m*s.T+1 ≤ s.B 1 :=
    Nat.succ_le_of_lt ((show m*s.T ≤ s.T^2 by rw [pow_two]; gcongr).trans_lt b)
  refine Nat.pow_le_pow_right (by decide) (le_trans ?_ (Nat.mul_le_mul_left _ h))
  rw [mul_add,mul_one]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (s.B_pos _)) _

lemma cap_short : Short (fun s => p.cap t s s.T) :=
  (Short.budget _).smaller fun s => p.cap_end t s

set_option exponentiation.threshold 1250 in
lemma label_slack (e : ℕ) : ∀ᶠ s in large,
    overhead p.K e (area m s s.T) (p.cap t s s.T) (dim s.T) ≤ 2^(s.B 1) := by
  have sz : Short (fun s => area m s s.T) := (Short.const 12).powT.mul (Short.budget m)
  have cert := (((sz.add sz).add (Short.const 2)).pow 1000).mul ((sz.add (Short.const 2)).pow e)
  have ints := (((Short.const 2).mul (p.cap_short t)).add (Short.const 1)).power dim_bound
  have prof := (sz.add (Short.const 1)).mul ((Short.const 2).mul ((Short.const (p.K+1)).mul ints))
  have l := prof.mul cert
  exact (((l.mul ((l.mul (Short.const 4)).pow 4)).add (Short.const 2)).pow p.K).tight

lemma depth_slack : ∀ᶠ s in large, p.depth (width t s s.T) (p.quota z s 0) ≤ s.D := by
  have x := (Short.const (2*p.L)).mul ((Short.const 2).mul (Short.budget (t+21)))
  have y := (Short.const p.a).powT.mul ((Short.budget z).mul (Short.budget 1))
  filter_upwards [(x.mul y).tight] with s h
  have a : 2^(s.B 1) ≤ s.N := Nat.pow_le_pow_right (by decide) (s.B_mono (by decide))
  rw [width_end,depth,patchBits,quota,terminals,Nat.sub_zero,Scale.D,pow_two]
  apply le_trans _ (Nat.mul_le_mul_left s.N (h.trans a))
  exact le_of_eq (by ac_rfl)

end SumProductProof.Grammar.Params

end

