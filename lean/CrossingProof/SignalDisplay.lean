import CrossingProof.BookTrace
import CrossingProof.CircuitDomain
import CrossingProof.TwosComplement

/- Chapter 8. §8.6. Joint compilation of a domain check, the displayed word and a signed unit. Off the valid input set only the checking bit is interpreted. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.First

open CircuitBook
variable {α : Type} {b m q w k l j : ℕ}

structure Display (c : Codec α) (lab : α → Fin b → Bool) (wt : α → ℤ) (m q : ℕ) where
  book : Book c.idx m q
  path : (c.idx → Bool) → Fin m → Bool
  unique : ∀ x y, book.Check x y ↔ path x = y
  guard : Link c.idx m
  valid : ∀ x, fetch x (path x) guard = true ↔ x ∈ Set.range c.val
  out : Fin b → Link c.idx m
  shows : ∀ i t, fetch (c.val t) (path (c.val t)) (out i) = lab t i
  sign : Fin 2 → Link c.idx m
  gives : ∀ i t, fetch (c.val t) (path (c.val t)) (sign i) = (wt t).testBit i

lemma display {c : Codec α} {lab : α → Fin b → Bool} {wt : α → ℤ}
    (ok : c.Fast w k) (showLab : (Codec.word _).Easy w c.src l lab)
    (pay : Digits w c.src j wt) (cost : k + (b*l + 2*j) ≤ m) (arity : max 4 w ≤ q) :
    Nonempty (Display c lab wt m q) := by
  have length : (Codec.word (Fin b)).len = b := Nat.card_fin _
  have gen := Makes.union showLab.make (pay.low 2)
  rw [length] at gen
  obtain ⟨D,mk,sub⟩ := gen.extend (coords_pull_val c).symm.subset
  have src : ∀ u ∈ coords c.idx, ∃ i, ∀ t : c.idx → Bool, id t i = u t := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i,fun _ => rfl⟩
  obtain ⟨book,v,uniq,read⟩ := compile (x := id) arity ((Makes.union ok.test mk).mono cost) src
  obtain ⟨g,hg⟩ := read _ (.inl rfl)
  have get (a : α → Bool) (ha : a ∈ (Codec.word _).ofFn lab ∪ lowBits 2 wt) :
      ∃ r, ∀ t, fetch (c.val t) (v (c.val t)) r = a t := by
    obtain ⟨u,hu,eq⟩ := sub ha
    obtain ⟨i,hi⟩ := read u (.inr hu)
    exact ⟨i,fun t => (hi (c.val t)).trans (congrFun eq t)⟩
  choose out hout using fun i : Fin b => get _ (.inl ⟨i,rfl⟩)
  choose sign hsign using fun i : Fin 2 => get _ (.inr ⟨i,rfl⟩)
  refine ⟨book,v,uniq,g,fun x => ?_,out,hout,sign,hsign⟩
  exact (congrArg (· = true) (hg x)).to_iff.trans decide_eq_true_iff

end SumProductProof.First

end

