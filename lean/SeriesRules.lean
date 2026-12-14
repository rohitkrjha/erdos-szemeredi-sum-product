import TwoLetters
import OneDenominator
import IntegerSeries
import SeriesCut

/- Basic rules for the upper estimates at one prime. All maps run over
the integers even when the application subsequently reduces them. -/
set_option autoImplicit false
set_option maxHeartbeats 815000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter
variable {S X Y : Type} [Finite X] [Finite Y] {H : Book S} {B : Board S X} {C : Board S Y}
    {x : X → ℤ} {y : Y → ℤ} {p k : ℕ} {a b u v ρ : ℝ}

lemma Budget.pull (h : Budget H p ρ B x a u) {f : Y → X}
    (hf : C.Local B f) (e : ∀ i, y i = x (f i)) :
    Budget H p ρ C y a u := by
  rw [show y = fun i => x (f i) from funext e]
  exact h.contract (Board.res_pull x hf)

lemma Plain.pull (h : Plain H p ρ B x a) {f : Y → X}
    (hf : C.Local B f) (e : ∀ i, y i = x (f i)) :
    Plain H p ρ C y a := by
  rw [show y = fun i => x (f i) from funext e]
  exact h.move (Board.res_pull x hf)

lemma Plain.initial (hx : H.val B x ≤ ↑a) (p : ℕ) (ρ : ℝ) : Plain H p ρ B x a := by
  intro ε he
  filter_upwards with n
  exact (Budget.plain (H.power_le hx n) p ρ).mono
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le) (Nat.cast_nonneg _))
    (by positivity)

lemma Plain.shift {j : ℕ} (hx : H.val B x ≤ ↑(a + rate p ρ j)) :
    Plain H p ρ B ((p:ℤ)^j • x) a := by
  intro ε he
  filter_upwards with n
  rw [tpow_scale,← pow_mul]
  refine Budget.mono (Budget.atom ?_) le_rfl (by positivity)
  refine (H.power_le hx n).trans (WithBot.coe_le_coe.mpr ?_)
  unfold rate
  push_cast
  linarith only [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) he.le]

lemma Plain.product (hx : Plain H p ρ B x a) (hy : Plain H p ρ C y b) :
    Plain H p ρ (B.prod C) (tmul x y) (a+b) := by
  intro ε he
  filter_upwards [hx _ (half_pos he),hy _ (half_pos he)] with n hn hm
  let f : (Fin n → X × Y) → (Fin n → X) × (Fin n → Y) :=
    fun z => (Prod.fst ∘ z,Prod.snd ∘ z)
  refine ((hn.product hm).pull (f:=f) (C:=(B.prod C).pow n) (y:=tpow (tmul x y) n)
    (fun _ _ _ h => ⟨fun i => (h i).1,fun i => (h i).2⟩) ?_).mono
      (by exact le_of_eq (by ring)) (by exact le_of_eq (by ring))
  intro z
  simp [f,Finset.prod_mul_distrib]

lemma Plain.tight {h : ℝ} (ha : ∀ ε : ℝ, 0 < ε → Plain H p ρ B x (h+ε)) :
    Plain H p ρ B x h := by
  intro ε he
  filter_upwards [ha _ (half_pos he) _ (half_pos he)] with n hn
  exact hn.mono (by exact le_of_eq (by ring)) (by gcongr;linarith)

lemma Plain.all (h : Plain H p ρ B x a) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      Budget H p ρ (B.pow n) (tpow x n) (n*(a+ε)+C) (n*ε) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h ε he)
  let r := |H.real B x-(a+ε)|
  refine ⟨N*r,by unfold r; positivity,fun n => ?_⟩
  rcases le_total N n with hle|hle
  · exact (hN n hle).mono (le_add_of_nonneg_right (by unfold r; positivity)) le_rfl
  refine (Budget.plain (H.power_le (H.val_le_real B x) n) p ρ).mono ?_ (by positivity)
  have hs := mul_le_mul_of_nonneg_left (le_abs_self (H.real B x-(a+ε)))
    (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have ht := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle : (n:ℝ) ≤ N) (abs_nonneg (H.real B x-(a+ε)))
  unfold r
  linarith only [hs.trans ht]

end
end Ledger
