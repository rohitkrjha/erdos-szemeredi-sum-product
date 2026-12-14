import ExpansionBatching

/- Pass from arbitrarily small exponential losses to actual comparison in every context. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Menu
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

open Dyad
variable {X Y : Type} [Finite X] [Finite Y] {P : Board S X} {Q : Board S Y}
    {f : X → ℤ} {g : Y → ℤ} {a b c d : ℕ} {r s : ℝ}

open Filter
variable {ε δ : ℝ}

lemma Pieces.context {r : ℝ} (h : Pieces A (B^m) r) (hr : 1 ≤ r)
    (f : S → R) (C L : Menu R) :
    Pieces (Menu.alt (Menu.send f A * C^m) (L^m)) ((Menu.alt (Menu.send f B * C) L)^m) r := by
  apply Pieces.alt
  · have t := (h.send f).mul (Pieces.id (C^m))
    rw [map_pow,mul_one,← mul_pow] at t
    exact t.up ((Refines.incl Finset.subset_union_left).pow _)
  exact Pieces.basic ((Refines.incl Finset.subset_union_right).pow m) hr

theorem compare_blocks
    (h : ∀ δ : ℝ, 0 < δ → ∃ (m : ℕ) (L : Menu S),
      0 < m ∧ Compare (A^m) L ∧ Pieces L (B^m) (exp (δ*m))) :
    Compare A B := by
  intro R _ _ f C L
  apply Sim.of_batches
  intro D hd ε he a
  obtain ⟨k,J,hk,t,g⟩ := h _ (half_pos he)
  have w := t f (C^k) (L^k)
  rw [map_pow] at w
  exact Batches.of_pieces hd he hk
    (((Raises.basic _ k).mul (Raises.basic _ k)).alt (Raises.basic _ k))
    w (g.context (Real.one_le_exp (by positivity)) f C L) a

theorem compare_expansions
    (h : ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 0 < m ∧ Pieces (A^m) (B^m) (exp (δ*m))) :
    Compare A B := by
  apply compare_blocks
  intro δ hδ
  obtain ⟨m,hm,w⟩ := h δ hδ
  exact ⟨m,_,hm,rules.same _,w⟩

variable [Finite S] [Nonempty S]
theorem compare_of_prices (h : ∀ p, Price p → p A ≤ p B) : Compare A B := by
  apply compare_blocks
  intro δ hδ
  obtain ⟨m,hm⟩ := exists_nat_gt (2 * log 2 / δ)
  have hp : 0 < m := by
    have ha := Real.log_pos (by norm_num : (1:ℝ) < 2)
    exact_mod_cast (lt_trans (by positivity) hm : (0:ℝ) < m)
  obtain ⟨L,k⟩ := Arbiter.release rules units h m
  let n := L+1
  refine ⟨m*n,_,Nat.mul_pos hp (Nat.succ_pos L),k n,?_⟩
  have t : Pieces (base S) 1 2 := by
    simpa only [base,Nat.card_fin,Nat.cast_ofNat] using
      (Pieces.diag (X:=Fin 2) (id : S → S))
  have u := (Pieces.id (B^(m*n))).mul (t.power (n+L))
  rw [one_pow,mul_one,one_mul] at u
  apply u.bigger
  change Dyad.box (n+L) ≤ _
  rw [← Dyad.expo,Nat.cast_add,Nat.cast_mul]
  apply Real.exp_le_exp.mpr
  have hl : (L:ℝ) ≤ n := by exact_mod_cast Nat.le_succ L
  nlinarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ hδ).mp hm).le (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left hl (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

end
end Ledger.Menu
