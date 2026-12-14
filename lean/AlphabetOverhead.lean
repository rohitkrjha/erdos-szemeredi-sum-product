import CopyingFilter

/- The extra common index has size at most a fixed multiple of the desired alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Copy
noncomputable section
open Classical
open Real (log exp)

variable {S I J : Type} [Fintype I] {q : ℕ}

def rate (I : Type) [Fintype I] := 2*(1+Fintype.card I)+1

lemma label_log (I : Type) [Fintype I] (q : ℕ) (h : 0 < q) :
    log (Nat.card (Label I q)) ≤ log (rate I) + log q := by
  have c : Nat.card (Label I q) ≤ rate I * q := by
    simp only [Label,limit,rate,Nat.card_fin,add_mul,one_mul,mul_assoc]
    omega
  have a : 0 < rate I := Nat.succ_pos _
  rw [← Real.log_mul (by positivity) (by positivity),← Nat.cast_mul]
  exact Real.log_le_log (by simp [Label];positivity) (by exact_mod_cast c)

lemma remove_overhead {a b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ q : ℕ, ∀ [NeZero q], a * log q ≤ b * log q + c*log (Nat.card (Label I q))) :
    a ≤ b + c := by
  have r := Real.log_pos (by norm_num : (1:ℝ)<2)
  apply le_of_mul_le_mul_right _ r
  apply Tariff.slope (c:=c*log (rate I))
  intro n
  have u := h (2^n)
  have v := mul_le_mul_of_nonneg_left (label_log I _ (by positivity : 0 < (2:ℕ)^n)) hc
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at u v
  linarith only [u,v]


end
end Ledger.Copy
