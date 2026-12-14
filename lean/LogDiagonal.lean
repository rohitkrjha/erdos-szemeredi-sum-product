import HomogeneousPrices

/- The price of every finite common label is determined by one binary price. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Tariff
noncomputable section
open Classical
open Real (log exp)

open Menu
open scoped Pointwise
variable {S R T X Y I J : Type} {A B : Menu S} {x y : Tile S}
    {U V : Pack S} {a b c : ℝ}

lemma slope (h : ∀ n : ℕ, n*a ≤ n*b+c) : a ≤ b := by
  by_contra! g
  obtain ⟨n,hn⟩ := exists_nat_gt (c/(a-b))
  linarith only [h n,(div_lt_iff₀ (sub_pos.mpr g)).mp hn]

variable (p : Tariff S) [Finite J] (u : J → S)

lemma diag_mono [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {m n : ℕ}
    (h : (m:ℝ)*log (Nat.card X) ≤ (n:ℝ)*log (Nat.card Y)) :
    (m:ℝ)*p.tile (Tile.diag u X) ≤ (n:ℝ)*p.tile (Tile.diag u Y) := by
  rw [← p.tile_pow,← p.tile_pow,Tile.diag_power,Tile.diag_power]
  apply p.tile_mono
  apply Tile.diag_label_le
  rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin]
  have h' := Real.exp_le_exp.mpr h
  rw [Real.exp_nat_mul,Real.exp_nat_mul,
    Real.exp_log (by exact_mod_cast (Nat.card_pos (α:=X))),
    Real.exp_log (by exact_mod_cast (Nat.card_pos (α:=Y)))] at h'
  exact_mod_cast h'

lemma diag_log (X : Type) [Finite X] [Nonempty X] :
    p.tile (Tile.diag u X) = p.tile (Tile.diag u (Fin 2)) / log 2 * log (Nat.card X) := by
  let e := log (Nat.card X)
  let d := p.tile (Tile.diag u (Fin 2))
  have he : 0 ≤ e := Real.log_nonneg (by exact_mod_cast (Nat.card_pos (α:=X)))
  have hd : 0 ≤ d := p.tile_pos _
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have h (n : ℕ) :
      (n:ℝ)*p.tile (Tile.diag u X) ≤ n*(d/log 2*e)+d ∧
      (n:ℝ)*(d/log 2*e) ≤ n*p.tile (Tile.diag u X)+d := by
    let k := ⌊(n:ℝ)*e/log 2⌋₊
    have hk : (k:ℝ) ≤ n*e/log 2 := Nat.floor_le (by positivity)
    have hl : n*e/log 2 < k+1 := Nat.lt_floor_add_one _
    have w : log (Nat.card (Fin 2)) = log 2 := by simp
    have q := p.diag_mono u (X:=Fin 2) (Y:=X) (m:=k) (n:=n)
      (by rw [w]; exact (le_div_iff₀ h2).mp hk)
    have t := p.diag_mono u (X:=X) (Y:=Fin 2) (m:=n) (n:=k+1)
      (by rw [w,Nat.cast_succ]; exact ((div_lt_iff₀ h2).mp hl).le)
    rw [Nat.cast_succ] at t
    change (k:ℝ)*d ≤ _ at q
    change _ ≤ ((k:ℝ)+1)*d at t
    simp only [div_eq_mul_inv] at hk hl ⊢
    constructor <;> linarith only [q,t,mul_le_mul_of_nonneg_right hk hd,
      mul_le_mul_of_nonneg_right hl.le hd]
  exact le_antisymm (slope fun n => (h n).1) (slope fun n => (h n).2)

end
end Ledger.Tariff
