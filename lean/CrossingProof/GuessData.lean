import CrossingProof.SummaryCode
import CrossingProof.GroupSummary

/- Chapter 8. §8.7. A guess is a fixed-length array of optional rows in decreasing code order. The all-zero empty code puts all unused slots together at the end. Its payload is the multiset of occupied slots. -/
set_option autoImplicit false
set_option maxHeartbeats 1790000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)


abbrev Index (s : Scale) := Fin (groupCap s)
abbrev Pad := Index s → Option B.A.Row
abbrev Guess (m : Len s) := B.Field m × B.Pad

abbrev padCode := Codec.pi fun _ : Index s => B.fmt.row.option
abbrev guessCode (m : Len s) := (B.fieldCode m).prod B.padCode
def rank (x : Option B.A.Row) : (Fin (2^B.fmt.row.option.len))ᵒᵈ :=
  OrderDual.toDual (B.fmt.row.option.encNat x)
def sorted (v : B.Pad) := Monotone (B.rank ∘ v)
def job {m : Len s} (f : B.Field m) : B.Job := ⟨m,f.1.2,f.2⟩

def pass {m : Len s} (u : B.Guess m) :=
  B.sorted u.2 ∧ B.describes u.1.1.1 (B.job u.1) (Slots.contents u.2)

abbrev Witness (m : Len s) := {u : B.Guess m // B.pass u}
abbrev witnessCode (m : Len s) := (B.guessCode m).subtype B.pass
def label {m : Len s} (u : B.Witness m) := B.wordAt u.val.1
def weight {m : Len s} (u : B.Witness m) := B.A.weights (Slots.contents u.val.2)

lemma rank_inj : Function.Injective B.rank := B.fmt.row.option.encNat.injective

lemma guess_unique {u v : B.Pad} (a : B.sorted u) (b : B.sorted v)
    (e : Slots.contents u = Slots.contents v) : u = v :=
  Slots.unique B.rank_inj a b e

lemma guess_of (g : Multiset B.A.Row) (h : g.card ≤ groupCap s) :
    ∃ v, B.sorted v ∧ Slots.contents v = g :=
  Slots.exists_sorted (I:=Index s) B.rank g (by simpa [Index] using h)

lemma occupied_size (v : B.Pad) : (Slots.contents v).card ≤ groupCap s :=
  (Slots.card_le v).trans (Fintype.card_fin _).le

lemma job_field (k : B.A.Key) (j : B.Job) : B.job (B.field k j) = j := rfl

end SumProductProof.Second.Book

end

