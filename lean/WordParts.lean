import TwoLetters
import OneDenominator

/- Separate the words by the number of copies of the second letter.
No estimate is lost to an unspecified asymptotic constant. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X : Type} {n : ℕ} {a b d θ : ℝ}

def low (n : ℕ) (θ : ℝ) := Finset.univ.filter fun u : Fin n → Bool => (counts u:ℝ) < θ*n
def high (n : ℕ) (θ : ℝ) := Finset.univ.filter fun u : Fin n → Bool => ¬(counts u:ℝ) < θ*n

def early (x y : X → ℤ) (n : ℕ) (θ : ℝ) := ∑ u ∈ low n θ, strand x y u
def late (x y : X → ℤ) (n : ℕ) (θ : ℝ) := ∑ u ∈ high n θ, strand x y u

lemma cuts (x y : X → ℤ) (n : ℕ) (θ : ℝ) :
    tpow (x+y) n = early x y n θ + late x y n θ := by
  rw [strand_sum,early,late,low,high,Finset.sum_filter_add_sum_filter_not]

lemma card_bound (A : Finset (Fin n → Bool)) : (A.card:ℝ) ≤ exp (n * log 2) := by
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  have ha := Finset.card_le_univ A
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at ha
  exact_mod_cast ha

lemma card_log_bound (A : Finset (Fin n → Bool)) : log A.card ≤ n * log 2 := by
  by_cases h : A.card = 0
  · simpa [h] using (show 0 ≤ (n:ℝ) * log 2 from
      mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by norm_num)))
  exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).mpr (card_bound A)

variable [Finite X] {x y : X → ℤ}

lemma early_bound (hx : Arch x a) (hy : Arch y (a+d)) (hd : 0 ≤ d) (n : ℕ) (θ : ℝ) :
    Arch (early x y n θ) (n * (a + θ*d + log 2)) := by
  rw [early,mul_add]
  refine Arch.sum ?_ (card_bound _)
  intro u hu
  refine (word_arch hx hy u).mono ?_
  have hl := (Finset.mem_filter.mp hu).2
  unfold charge
  linarith only [mul_le_mul_of_nonneg_right hl.le hd]

lemma portion_bound (hx : Arch x a) (hy : Arch y a) (A : Finset (Fin n → Bool)) :
    Arch (∑ u ∈ A, strand x y u) (n * (a + log 2)) := by
  rw [mul_add]
  refine Arch.sum ?_ (card_bound _)
  intro u _
  simpa [charge] using word_arch hx hy u

lemma late_bound {H : Book S} {B : Board S X} {D : Finset S} (hD : D.Nonempty)
    (hL : B.supp ⊆ D) {h g : ℝ} (hg : 0 ≤ g) (hx : H.val B x ≤ ↑h)
    (hy : H.val B y ≤ ↑(h-g)) (n : ℕ) (θ : ℝ) :
    H.val (B.pow n) (late x y n θ) ≤ ↑(n * (h - θ*g + H.toll D)) := by
  rw [late,show n * (h - θ*g + H.toll D) =
    n * (h - θ*g) + H.width D * (n * log 2) by unfold Book.toll; ring]
  refine H.sum hD ((B.supp_pow _).trans hL) ?_ (card_log_bound _)
  intro u hu
  have hh := le_of_not_gt (Finset.mem_filter.mp hu).2
  refine (H.by_letter u hx hy).trans (WithBot.coe_le_coe.mpr ?_)
  unfold charge
  linarith only [mul_le_mul_of_nonneg_right hh hg]

end
end Ledger
