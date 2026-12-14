import CrossingProof.PlanCount
import CrossingProof.PostingOrder
import CrossingProof.SeatRules

/- Chapter 8. §8.5. Route memory requests and ordinary postings through a single padded array. The source at each address contributes a credit exactly when that input bit is true. -/
set_option autoImplicit false
set_option maxHeartbeats 1560000
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable {s : Scale} [s.Ample]

def credit : Amt s := ⟨-((2 ^ span s : ℕ) : ℤ), by rw [Int.natAbs_neg,Int.natAbs_natCast]⟩

abbrev Posts (s : Scale) := Fin (arity s) ⊕ Fin 3 ⊕ Fin (requests s)
abbrev AllPosts (s : Scale) := Option (Seat s × Posts s)

def post (h : Option s.Header) (v : Packet s) : Posts s → Letter s
  | .inl j => ⟨.inl (v.body.notes j).1,(v.body.notes j).2⟩
  | .inr (.inl j) => ⟨.inr (.inl j),v.body.special j⟩
  | .inr (.inr j) => ⟨.inr (.inr (request h v j)), Sim.oneAmt⟩

def give (h : s.Header) : Letter s :=
  ⟨.inr (.inr h.1),if h.2.1 then credit else Sim.zeroAmt⟩

def raw (h : s.Header) (u : Plan s) : AllPosts s → Letter s
  | none => give h
  | some (a,j) => post (tag h a) (u a) j

lemma allPosts_bound : Fintype.card (AllPosts s) ≤ Fintype.card (Pos (ch s)) := by
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_sum,Fintype.card_sum]
  simp only [Fintype.card_fin]
  rw [show arity s + (3 + requests s) = requests s + (arity s + 3) by omega]
  simpa only [Nat.card_eq_fintype_card] using requests_bound s

def allot (s : Scale) [s.Ample] : AllPosts s ↪ Pos (ch s) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le allPosts_bound)

def letters (h : s.Header) (u : Plan s) : Mail s :=
  Function.extend (allot s) (raw h u) (fun _ => ⟨.inr (.inl 0), Sim.zeroAmt⟩)

def cargo (x : s.Input) (i : s.Pin) (v : Plans s) (p : s.pid) :=
  letters (header x i p) (v p)

def balance (x : s.Input) (i : s.Pin) (v : Plans s) (d : Addr s) :=
  ∑ p, ∑ j, charge (cargo x i v p j) d

lemma sum_letters (h : s.Header) (u : Plan s) (d : Addr s) :
    ∑ j, charge (letters h u j) d =
      charge (give h) d + ∑ a, ∑ j, charge (post (tag h a) (u a) j) d := by
  trans ∑ j, charge (raw h u j) d
  · symm
    apply Fintype.sum_of_injective (allot s) (allot s).injective
    · intro j off
      rw [letters,Function.extend_apply' _ _ j off]
      exact congrFun (postAt_zero _) d
    intro j
    rw [letters,(allot s).injective.extend_apply]
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  rfl

end SumProductProof.Host

end

