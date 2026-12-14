import Mathlib

/- Finite differences and the residual in replacing one step by a rare large step. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C : ℝ}
variable {G : Type} [AddCommGroup G] {v : G} {f : G → ℝ}

lemma walk (h : ∀ x, |f (x+v)-f x| ≤ B) (x : G) (n : ℕ) :
    |f (x+n • v)-f x| ≤ n*B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,← add_assoc,Nat.cast_succ,add_mul,one_mul,add_comm _ B]
    exact (abs_sub_le _ (f (x+n • v)) _).trans (add_le_add (h _) ih)

lemma walk_int (h : ∀ x, |f (x+v)-f x| ≤ B) (x : G) (t : ℤ) :
    |f (x+t • v)-f x| ≤ |(t:ℝ)| * B := by
  rcases le_total 0 t with ht|ht
  · lift t to ℕ using ht
    simpa using walk h x t
  have e := walk h (x+t • v) (-t).toNat
  rw [← natCast_zsmul,Int.toNat_of_nonneg (neg_nonneg.mpr ht),neg_smul,add_neg_cancel_right,abs_sub_comm] at e
  rw [abs_of_nonpos (by exact_mod_cast ht : (t:ℝ) ≤ 0)]
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (neg_nonneg.mpr ht),Int.cast_neg] at e
  exact e

lemma series (f : ℕ → ℝ) (n : ℕ) :
    (∑ i : Fin n, (f (i.val+1) - f i.val)) = f n - f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1) - f i),Finset.sum_range_sub]

lemma long_step (h : ∀ x, |(f (x+v+v)-f (x+v)) - (f (x+v)-f x)| ≤ B)
    (hb : 0 ≤ B) (x : G) (n : ℕ) :
    |n*(f (x+v) - f x) - (f (x+n • v)-f x)| ≤ n*(n*B) := by
  let u (n : ℕ) := f (x+n • v)
  have t : (∑ i : Fin n, (f (x+v)-f x - (u (i.val+1)-u i.val))) =
      n*(f (x+v)-f x) - (f (x+n • v)-f x) := by
    rw [Finset.sum_sub_distrib,series]
    simp [u,mul_sub]
  rw [← t]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have g (i : Fin n) : |f (x+v)-f x - (u (i.val+1)-u i.val)| ≤ n*B := by
    unfold u
    rw [succ_nsmul,← add_assoc,abs_sub_comm]
    exact (walk (f:=fun y => f (y+v)-f y) h x i.val).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) hb)
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => g i)


end
end Ledger.Smooth
