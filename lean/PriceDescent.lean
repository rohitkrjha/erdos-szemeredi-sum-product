import GradeExpansion
import SupplyBudgets

/- Chapter 7. Read a price at the visible sites. A restriction by an integer local kernel preserves the assigned grade discount, including the change of units. -/
set_option autoImplicit false
set_option maxHeartbeats 1780000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}

def tax (g : Stretch i) (q : Tariff S) := g.μ q / g.s q

lemma tax_nonneg (g : Stretch i) (q : Tariff S) : 0 ≤ tax g q := div_nonneg (g.nn q) (g.pos q).le

variable [Finite X] [Finite Y] {f : X → ℤ} {t : Y → ℤ}

def Below (g : Stretch i) (C : Menu S) (n : ℕ) (z : ℤ) (P : Board R X) (f : X → ℤ) :=
  ∀ q : Tariff S, (g.z q).val P f ≤ ↑(g.s q * (n * q C) - g.μ q * z)

lemma Below.price (h : Below g C n z P f) (e : P.Res f (Q.map i) t) (ht : t ≠ 0)
    (q : Tariff S) : q.tile (Tile.make ⟨Y,Q,t,ht⟩) ≤ (n:ℝ) * q C - tax g q * z := by
  have u := ((g.z q).contract e).trans (h q)
  rw [← Tariff.val_pull,g.scale,Tariff.live _ _ ht,Tariff.scale_cost] at u
  apply (mul_le_mul_iff_right₀ (g.pos q)).mp
  rw [tax,mul_sub,← mul_assoc (g.s q) (_ / _),mul_div_cancel₀ _ (g.pos q).ne']
  exact WithBot.coe_le_coe.mp u

lemma Below.record (h : Below g C n z P f) (e : P.Res f (Q.map i) t) (hn : 0 < n) :
    ∃ H, Rated H C (tax g) ∧ Eligible H n z Q t := by
  by_cases ht : t = 0
  · exact ⟨∅,by simp [Rated],fun k => (k ht).elim⟩
  let y := Tile.make (Pack.letter Q ht)
  refine ⟨{(n,z,y)},?_,fun _ => GWord.atom (Finset.mem_singleton_self _)⟩
  intro u hu
  rw [Finset.mem_singleton.mp hu]
  exact ⟨hn,h.price e ht⟩

end Ledger.Lift

end

