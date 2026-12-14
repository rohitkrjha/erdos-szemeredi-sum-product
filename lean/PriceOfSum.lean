import SumComparison
import IntegralTariff
import SharedPrice

/- The exact logarithmic sum estimate with no allowance per addition. -/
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

variable (p : Tariff S) [Finite X] [Finite Y]
    {P : Board S X} {Q : Board S Y} {f : X → ℤ} {g : Y → ℤ}

lemma sum_live [Fintype I] [Nonempty I] {D : Finset S} (hd : D.Nonempty)
    (hs : P.supp ⊆ D) (v : I → X → ℤ) (h : ∀ i, v i ≠ 0)
    (hw : ∀ i, p.val P (v i) ≤ ↑b) :
    p.val P (∑ i, v i) ≤ ↑(b+p.width D*log (Nat.card I)) := by
  by_cases ht : (∑ i, v i) = 0
  · simp [ht]
  let := hd.to_subtype
  let L (i : I) := Tile.make (Pack.letter P (h i))
  let A : Menu S := ⟨Finset.univ.image L,Finset.univ_nonempty.image L⟩
  have e : Set.range (Subtype.val : ↥D → S) = ↑D := Subtype.range_val
  have k : Menu.Compare (Menu.just (Tile.make (Pack.letter P ht)))
      (A * Menu.just (Tile.diag (Subtype.val : ↥D → S) I)) :=
    sum_compare (I:=I) (J:=↥D) (v:=v) (u:=(Subtype.val : ↥D → S)) (P:=P) (hs.trans e.ge) h (A:=A)
    (fun i => Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩) ht
  have hv : p A ≤ b := by
    apply p.upper
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact WithBot.coe_le_coe.mp ((p.live _ (h i)).symm.le.trans (hw i))
  rw [p.live P ht]
  apply WithBot.coe_le_coe.mpr
  apply le_trans (p.order k)
  rw [p.times,← tile,p.diag_width e]
  exact add_le_add_left hv _

lemma total {D : Finset S} (hd : D.Nonempty) (hs : P.supp ⊆ D) (A : Finset I)
    (v : I → X → ℤ) (hw : ∀ i ∈ A, p.val P (v i) ≤ ↑b) :
    p.val P (∑ i ∈ A, v i) ≤ ↑(b+p.width D*log A.card) := by
  let G := A.filter (fun i => v i ≠ 0)
  have t : ∑ i ∈ A, v i = ∑ j : ↥G, v j := by
    rw [Finset.sum_coe_sort G v]
    exact (Finset.sum_subset (Finset.filter_subset ..)
      (fun i hi ht => by simpa [G,hi] using ht)).symm
  rw [t]
  by_cases hg : G.Nonempty
  · let := hg.to_subtype
    refine le_trans (p.sum_live hd hs (fun i : ↥G => v i)
      (fun i => (Finset.mem_filter.mp i.property).2)
      (fun i => hw _ (Finset.mem_filter.mp i.property).1)) (WithBot.coe_le_coe.mpr ?_)
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast hg.card_pos)
        (by exact_mod_cast (Finset.card_filter_le A (fun i => v i ≠ 0)))) (p.width_pos D)) _
  have := Finset.not_nonempty_iff_eq_empty.mp hg
  rw [Finset.sum_coe_sort G v,this,Finset.sum_empty,p.dead]
  exact bot_le

end
end Ledger.Tariff
