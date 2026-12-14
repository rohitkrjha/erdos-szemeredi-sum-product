import CrossingProof.MatrixInverse
import CrossingProof.ArrayPanel
import CrossingProof.Weights

/- Chapter 8. §8.6. Cell tables have at most 2^(q+6) entries. Boundary coincidences and the sole weight at the corner require no further bits. -/
set_option autoImplicit false
set_option maxHeartbeats 1610000
noncomputable section
open Classical
namespace SumProductProof.First.Display

open CircuitBook
variable {α : Type} {n m q b : ℕ} {c : Codec α} {lab : α → Fin b → Bool} {wt : α → ℤ}
    (d : Display c lab wt (m+1) q) (r : Fin (n+1) ≃ Link c.idx (m+1))

abbrev Tile (p : Point n m) :=
  {z : Bool × Cable q // d.cell (r p.1) p.2 z.1 z.2}

def code {β : Type} [Finite β] (z : β) : ℕ := Finite.equivFin β z

lemma code_injective {β : Type} [Finite β] : Function.Injective (code (β:=β)) :=
  Fin.val_injective.comp (Finite.equivFin β).injective

def paint {p : Point n m} (v : d.Tile r p) (t : Port) :=
  if t = 1 ∨ t = 3 then code v.val.1 else code v.val.2

def table (p : Point n m) : LocalRule where
  state := d.Tile r p
  msg v t := (d.paint r v t,d.paint r v t)
  wt v := if p = (0,0) then price v.val.2 else 1

lemma table_small (p : Point n m) : (d.table r p).Small (q+6) := by
  have room : Nat.card (Bool × Cable q) = 2^(q+6) := by
    rw [Nat.card_prod,cables,show Nat.card Bool = 2 by simp,
      show q+6 = (q+5)+1 by rfl,pow_succ 2 (q+5),mul_comm]
  have bound (v : d.Tile r p) (t) : d.paint r v t < 2^(q+6) := by
    unfold paint
    split
    · apply (Finite.equivFin Bool v.val.1).isLt.trans_le
      rw [Nat.card_eq_fintype_card,Fintype.card_bool]
      exact Nat.le_self_pow (by omega) 2
    apply (Finite.equivFin (Cable q) v.val.2).isLt.trans_le
    rw [cables]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨(Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans room.le,
    bound,bound,?_⟩
  intro v
  change |if p = (0,0) then price v.val.2 else (1:ℤ)| ≤ 1
  split
  · exact price_bound _
  decide

def slab (h : b ≤ m+1) : Slab b where
  V := Point n m
  G := network n m
  terminal := terminal b
  panel := boundary_panel h
  rule := d.table r
  bit _ z := z.val.2 portBit

lemma small (h : b ≤ m+1) : (d.slab r h).Small ((n+1)*(m+1)) (q+6) := by
  refine ⟨?_,d.table_small r⟩
  change Nat.card (Point n m) ≤ _
  rw [Point,Nat.card_prod,Nat.card_fin,Nat.card_fin]

end SumProductProof.First.Display

end

