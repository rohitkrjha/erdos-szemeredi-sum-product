import SimultaneousDisplacement

/- In particular the distance between two midpoint positions is jointly convex. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Tariff
noncomputable section
open Classical
open Real (log exp)


open Menu
variable {S R : Type} {τ : Tariff S} {f g z : R → S}
    {a b c d r s : S}

lemma tile_mid [Nonempty R] (x : Tile R) (h : ∀ i, τ.Mid (f i) (g i) (z i)) :
    (τ.pull z).tile x ≤ ((τ.pull f).tile x + (τ.pull g).tile x)/2 :=
  Tile.cases x (fun W => τ.cost_mid W h)

lemma menu_mid [Nonempty R] (A : Menu R) (h : ∀ i, τ.Mid (f i) (g i) (z i)) :
    (τ.pull z) A ≤ ((τ.pull f) A + (τ.pull g) A)/2 := by
  refine (τ.pull z).upper (fun x hx => (tile_mid x h).trans ?_)
  exact div_le_div_of_nonneg_right (add_le_add
    ((τ.pull f).given (Gives.of_mem hx)) ((τ.pull g).given (Gives.of_mem hx))) (by norm_num)

lemma Mid.joint (l : τ.Mid a b r) (k : τ.Mid c d s) :
    τ.gap r s ≤ (τ.gap a c + τ.gap b d)/2 := by
  have t := menu_mid (τ:=τ) (f:=ports a c) (g:=ports b d) (z:=ports r s)
    (just (bit false true)) (by intro i;cases i;exact l;exact k)
  simp only [bit_cost,pull_gap,ports] at t
  apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1:ℝ)<2))
  linarith only [t]

lemma Mid.unique (l : τ.Mid a b r) (k : τ.Mid a b s) : τ.gap r s = 0 :=
  le_antisymm (by simpa using l.joint k) (τ.gap_pos _ _)

lemma Mid.reverse (l : τ.Mid a b r) : τ.Mid b a r := by
  rw [Mid,τ.gap_swap b r,τ.gap_swap r a,τ.gap_swap b a]
  exact ⟨l.2,l.1⟩

@[simp] lemma same_mid (τ : Tariff S) (a : S) : τ.Mid a a a := by simp [Mid]

end
end Ledger.Tariff
