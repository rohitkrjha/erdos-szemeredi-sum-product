import PriceLayers
import WordGrouping

/- At a fixed multiplicity the grade controls both inequalities. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Fork
noncomputable section
open Classical
open Real (log exp)

variable {S : Type} {p q : Tariff S} {T : Pack S} (f : Fork p T) {n : ℕ}

def grade (j : Fin (n+1)) : ℤ := (f.b:ℤ)*j.val - n

def part (j : Fin (n+1)) : (Fin n → T.X) → ℤ :=
  ∑ u ∈ Finset.univ.filter (fun u : Fin n → Bool => indexOfWord u = j), strand f.E f.Z u

lemma assemble (n : ℕ) : (↑(f.m^n):ℤ) • tpow T.x n = ∑ j : Fin (n+1), f.part j := by
  rw [Nat.cast_pow,← tpow_scale,f.split,strand_sum]
  exact (Finset.sum_fiberwise _ indexOfWord _).symm

lemma part_size (j : Fin (n+1)) :
    Arch (f.part j) (log (f.m^n:ℕ) + n*(-90:ℝ) + f.gamma*f.grade j) := by
  let a := n * (log f.m - 100:ℝ) + f.gamma*f.grade j
  refine (Arch.sum (a:=a) (v:=strand f.E f.Z) ?_ (card_bound _)).mono ?_
  · intro u hu
    have e : counts u = j.val := congrArg Fin.val (Finset.mem_filter.mp hu).2
    apply (word_arch f.normE f.normZ u).mono
    unfold a grade charge
    rw [e]
    push_cast
    exact le_of_eq (by ring)
  unfold a
  rw [Nat.cast_pow,Real.log_pow]
  have l := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  linarith only [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg n),Nat.cast_nonneg (α:=ℝ) n]

lemma part_cost (j : Fin (n+1)) {c μ : ℝ}
    (he : q.val T.B f.E ≤ ↑(c - q.tile (flag f.D) + μ))
    (hz : q.val T.B f.Z ≤ ↑(c - q.tile (flag f.D) - μ*(f.b-1:ℝ))) :
    q.val (T.B.pow n) (f.part j) ≤ ↑(n*c - μ*f.grade j) := by
  let a := n * (c - q.tile (flag f.D)) - μ*f.grade j
  apply le_trans (q.book.sum (a:=a) (v:=strand f.E f.Z) f.active
    ((T.B.supp_pow n).trans f.covered) ?_ (card_log_bound _))
  · change (↑(a + q.width f.D * (n*log 2)) : WithBot ℝ) ≤ _
    unfold a
    rw [q.flag_fee]
    exact WithBot.coe_le_coe.mpr (le_of_eq (by ring))
  intro u hu
  have e : counts u = j.val := congrArg Fin.val (Finset.mem_filter.mp hu).2
  apply le_trans (q.book.by_letter u he hz)
  apply WithBot.coe_le_coe.mpr
  unfold charge a grade
  rw [e]
  push_cast
  exact le_of_eq (by ring)

end
end Ledger.Fork
