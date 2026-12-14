import IntegerSeries

/- An upper bound below the real price supplies an integral approximation
modulo a large power of the prime. No optimization over valuations is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Finset Filter
variable {S X : Type} [Finite X] {H : Book S} {B : Board S X}
    {p k : ℕ} {ρ a u : ℝ} {x : X → ℤ} {D : Finset S}

lemma log_of_size {j : ℕ} (h : (j:ℝ) ≤ exp u) (hu : 0 ≤ u) : log j ≤ u := by
  rcases j.eq_zero_or_pos with e|e
  · simpa [e] using hu
  exact (Real.log_le_iff_le_exp (by positivity)).mpr h

lemma Budget.extract (h : Budget H p ρ B x a u) (hD : D.Nonempty) (hL : B.supp ⊆ D)
    (hr : 0 ≤ ρ) (hu : 0 ≤ u) (k : ℕ) :
    ∃ z : X → ℤ, (∀ i, ((p^k:ℕ):ℤ) ∣ x i - z i) ∧
      H.val B z ≤ ↑(a + rate p ρ k + H.width D * u) := by
  obtain ⟨s,rfl,hs,hp⟩ := h
  let v (i : s.J) := (p:ℤ)^s.index i • s.term i
  let J := Finset.univ.filter fun i => s.index i < k
  refine ⟨∑ i ∈ J, v i,?_,?_⟩
  · intro i
    have eq : s.apply p = ∑ j ∈ J, v j +
        ∑ j ∈ Finset.univ.filter (fun j => ¬ s.index j < k), v j :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [eq,Pi.add_apply,add_sub_cancel_left,Finset.sum_apply,Nat.cast_pow]
    apply Finset.dvd_sum
    intro j hj
    unfold v
    rw [Pi.smul_apply,smul_eq_mul]
    exact (pow_dvd_pow (p:ℤ) (le_of_not_gt (mem_filter.mp hj).2)).trans (dvd_mul_right ..)
  refine H.sum hD hL ?_ (log_of_size ((Nat.cast_le.mpr (card_le_univ J)).trans hs) hu)
  intro i hi
  refine Book.scale_le ((hp i).trans (WithBot.coe_le_coe.mpr ?_)) _
  have := (mem_filter.mp hi).2
  have := Real.log_natCast_nonneg p
  unfold rate
  gcongr

def order (p : ℕ) (ρ g : ℝ) (n : ℕ) : ℕ := ⌈(n:ℝ) * g / (4 * ρ * log p)⌉₊

lemma order_low (hp : p.Prime) {g : ℝ} (hr : 0 < ρ) (n : ℕ) :
    (n:ℝ)*g ≤ 4*ρ*log ((p^order p ρ g n:ℕ):ℝ) := by
  have hl := Real.log_pos (by exact_mod_cast hp.one_lt : (1:ℝ)<p)
  rw [Nat.cast_pow,Real.log_pow]
  have h : (n:ℝ)*g / (4*ρ*log p) ≤ order p ρ g n := Nat.le_ceil _
  linarith only [(div_le_iff₀ (by positivity)).mp h]

lemma order_high (hp : p.Prime) {g : ℝ} (hr : 0 < ρ) (hg : 0 < g) (n : ℕ) :
    rate p ρ (order p ρ g n) ≤ n*g/4 + ρ*log p := by
  have hl := Real.log_pos (by exact_mod_cast hp.one_lt : (1:ℝ)<p)
  have h : (order p ρ g n:ℝ) < (n:ℝ)*g / (4*ρ*log p)+1 := Nat.ceil_lt_add_one (by positivity)
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ (by positivity)] at h
  unfold rate
  linarith only [h]

lemma big {c : ℝ} (hc : 0 < c) (a : ℝ) : ∀ᶠ n : ℕ in atTop, a < (n:ℝ)*c := by
  obtain ⟨n,h⟩ := exists_nat_gt (a/c)
  filter_upwards [eventually_ge_atTop n] with k hk
  exact (div_lt_iff₀ hc).mp (h.trans_le (Nat.cast_le.mpr hk))
lemma Plain.approximation {g h : ℝ} (hg : 0 < g) (hp : p.Prime) (hr : 0 < ρ)
    (hD : D.Nonempty) (hL : B.supp ⊆ D) (ha : Plain H p ρ B x (h-g)) :
    ∀ᶠ n : ℕ in atTop, ∃ y : (Fin n → X) → ℤ,
      (∀ z, ((p^order p ρ g n:ℕ):ℤ) ∣ tpow x n z - y z) ∧
      H.val (B.pow n) y ≤ ↑(n*(h-g/2)) := by
  let ε := g/8/(1+H.width D)
  have hw := H.positive D
  have he : 0 < ε := by unfold ε; positivity
  have eq : (1+H.width D)*ε = g/8 := mul_div_cancel₀ _ (by positivity)
  filter_upwards [ha ε he,big (show 0 < g/8 by positivity) (ρ*log p)] with n hn hl
  obtain ⟨y,hy,hb⟩ := hn.extract hD ((B.supp_pow _).trans hL)
    hr.le (by positivity) (order p ρ g n)
  refine ⟨y,hy,hb.trans (WithBot.coe_le_coe.mpr ?_)⟩
  linarith only [hl,order_high hp hr hg n,congrArg (fun t => (n:ℝ)*t) eq]

end
end Ledger
