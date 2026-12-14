import StrongCongruence
import SmallRemainder

/- An archimedean test implies a uniform price bound for every
integral lift through a modulus large compared to the Euclidean size.
The second lift has no a priori size restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 890000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X : Type} [Finite X] {H : Book S} {B : Board S X} {D : Finset S}
    {x y : X → ℤ} {m : ℕ} {u b : ℝ}

lemma test_parameters {v : ℝ} (hv : 0 ≤ v) (τ : ℝ) :
    ∃ θ G : ℝ, 0 < θ ∧ θ * (2*(v + log 2)) ≤ 1 ∧ τ ≤ G ∧ 2*τ+1 ≤ θ * G := by
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  let θ := 1 / (2*(v + log 2))
  have hp : 0 < θ := by unfold θ; positivity
  refine ⟨θ,max τ ((2*τ+1)/θ),hp,?_,le_max_left ..,?_⟩
  · exact (div_mul_cancel₀ 1 (by positivity : (2*(v + log 2)) ≠ 0)).le
  rw [← div_le_iff₀' hp]
  exact le_max_right ..

theorem Tested.congruence (ht : Tested H) (hD : D.Nonempty) (hL : B.supp ⊆ D)
    (hm : 0 < m) (hi : ∀ i, (m:ℤ) ∣ x i - y i) (hu : 0 ≤ u)
    (hx : Arch x u) (hs : 2*u+4 ≤ log m)
    (hy : H.val B y ≤ ↑b) :
    H.val B x ≤ ↑(b + (4*H.toll D+2)) := by
  by_contra! hh
  have hn : x ≠ 0 := by intro h; simp [h] at hh
  rw [H.val_eq_real B hn,WithBot.coe_lt_coe] at hh
  obtain ⟨v₁,hv₁,hx₁⟩ := Arch.exists_rate (x-y)
  obtain ⟨v₂,_,hy₂⟩ := Arch.exists_rate y
  let v := max v₁ v₂
  have hv : 0 ≤ v := hv₁.trans (le_max_left ..)
  have h₁ : Arch (x-y) v := hx₁.mono (le_max_left ..)
  have h₂ : Arch y v := hy₂.mono (le_max_right ..)
  obtain ⟨θ,G,_,hθ,hG,hθG⟩ := test_parameters hv (H.toll D)
  obtain ⟨n,hN⟩ := exists_nat_gt (max 1 G)
  obtain ⟨hn₁,hn₂⟩ := max_lt_iff.mp hN
  let d := 2 * (n:ℝ) * (v + log 2)
  have hd : 0 ≤ d := by
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    unfold d; positivity
  have lo := hx.tpow (2*n)
  have hz : Arch (-late (x-y) y (2*n) (1/2)) (↑(2*n:ℕ)*u+d) := by
    apply Arch.neg
    refine (portion_bound h₁ h₂ _).mono ?_
    unfold d
    push_cast
    linarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) hu]
  have ht' := pay hD hL (H.val_le_real B x)
    (y:=y) (g:=4*H.toll D+2) (hy.trans (WithBot.coe_le_coe.mpr (by linarith))) le_rfl n
  have he : ↑(2*n:ℕ)*u+θ*d+log 2 ≤ log (↑(m^n:ℕ)) - 1 := by
    rw [Nat.cast_pow,Real.log_pow]
    unfold d
    push_cast
    linarith only [Real.log_two_lt_d9,hn₁,
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n : (0:ℝ) ≤ n),
      mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have g := ht.small hD ((B.supp_pow _).trans hL) (pow_pos hm n) (match_power hi n)
    lo hz hd he hG hθG ((H.neg ..).le.trans ht')
  rw [H.power,H.val_eq_real B hn,
    ← WithBot.coe_nsmul,nsmul_eq_mul,WithBot.coe_le_coe] at g
  push_cast at g
  linarith

end
end Ledger
