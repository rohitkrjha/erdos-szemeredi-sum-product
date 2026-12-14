import CrossingProof.PartitionLayer
import CrossingProof.WindowPorts
import CrossingProof.ObservedBits
import CrossingProof.EncodingLists

/- Chapter 8. §8.4. A description stores only a multiset of records admitting a connected layout. Layouts are chosen once for all descriptions, so they contribute no factor to the count. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Classical
namespace SumProductProof.Grammar.CutDeck

open Function Window
variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
variable {L : CutDeck b D rate cap}

structure Layout (L : CutDeck b D rate cap) where
  k : ℕ
  W : Window b k
  row : W.V → L.R
  id : L.Id
  part : ∀ v, L.part (row v) = id
  leader : ∃ v, L.name (row v) = id
  term : ∀ v, W.terminal v = L.terminal (row v)
  small : Nat.card W.V ≤ cap
  cross : ∀ d, L.outer (onPorts L.sock row d) ↔ d ∈ Set.range W.stub
  inside : W.Inside (onPorts L.sock row)
  lift : W.G.OpenLift (List.ofFn W.stub)
  pos : (∀ v, W.terminal v = none) → 0 < k

@[ext] structure Desc (L : CutDeck b D rate cap) where
  rows : Multiset L.R
  spec : ∃ a : L.Layout, Multiset.tab a.row = rows

namespace Desc
variable (d : L.Desc)
def layout : L.Layout := d.spec.choose
abbrev k := d.layout.k
abbrev W : Window b d.k := d.layout.W
abbrev row := d.layout.row
lemma tab_row : Multiset.tab d.row = d.rows := d.spec.choose_spec
def edge (s : Fin d.k) := onPorts L.sock d.row (d.W.stub s)
abbrev rule (v : d.W.V) := L.rule (d.row v)
abbrev size := d.rows.card
abbrev terms := L.terms d.rows
abbrev mass (q : ℕ) := L.mass q d.rows
abbrev cost := L.cost d.rows
lemma card : Nat.card d.W.V = d.size := (Multiset.card_tab d.row).symm.trans
  (congrArg Multiset.card d.tab_row)
lemma small : d.size ≤ cap := d.card.ge.trans d.layout.small
lemma k_le : d.k ≤ 4*d.size := by
  have h := Nat.card_le_card_of_injective _ d.W.inj
  rw [Nat.card_fin,Nat.card_prod,d.card,Nat.card_fin,mul_comm] at h
  exact h
lemma size_pos : 0 < d.size := Nat.card_pos.trans_eq d.card
lemma terms_zero : d.terms = 0 ↔ ∀ v, d.W.terminal v = none := by
  rw [terms,Knit.terms_zero,← d.tab_row]
  simp [W,row,d.layout.term]
lemma k_pos (h : d.terms = 0) : 0 < d.k := d.layout.pos (d.terms_zero.mp h)
end Desc

lemma finite_desc (L : CutDeck b D rate cap) :
    Finite L.Desc ∧ Nat.card L.Desc ≤ (Nat.card L.R+1)^cap :=
  finite_card_soup (f:=Desc.rows) (fun _ _ => Desc.ext) Desc.small
instance : Finite L.Desc := (finite_desc L).1
lemma card_desc (L : CutDeck b D rate cap) : Nat.card L.Desc ≤ (Nat.card L.R+1)^cap :=
  (finite_desc L).2
def flat (p : Multiset L.Desc) := p.bind Desc.rows

end SumProductProof.Grammar.CutDeck

end

