import CrossingProof.JoinLists

/- Chapter 8. §8.7. A bounded array of named postings and the special case of one posting at each coordinate. This also handles the empty alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 1620000
noncomputable section
open Classical
namespace SumProductProof.Second

open Codec Soup
variable {s : Scale} {X Y C D I : Type} {n m : ℕ}
  {x : Codec X} {y : Codec Y} {c : Codec C} {d : Codec D}

lemma Emit.array [Fintype I] {f : X → C → ℤ} (card : Nat.card I ≤ room s n)
    (p : I → X → C) (v : I → X → ℤ)
    (addr : ∀ i, c.Easy (fan s) x.src (fee s n) (p i))
    (a : ∀ i, Digits (fan s) x.src (fee s n) (v i))
    (b : ∀ i r, (v i r).natAbs ≤ amplitude s)
    (spec : ∀ r, f r = ∑ i, postAt (p i r) (v i r)) : Emit s x c n f :=
  ⟨⟨I,card,fun i r => some (p i r),v,fun i => (addr i).some,a,b⟩,spec⟩

lemma Emit.each [Finite C] {f : X → C → ℤ} (card : Nat.card C ≤ room s n)
    (a : ∀ i, Digits (fan s) x.src (fee s n) (fun r => f r i))
    (b : ∀ i r, (f r i).natAbs ≤ amplitude s) : Emit s x c n f := by
  let := Fintype.ofFinite C
  refine Emit.array card (fun i _ => i) (fun i r => f r i) (fun i => .const i) a b ?_
  intro r
  funext i
  simp [Finset.sum_apply,postAt]

lemma Emit.singleton {f : X → ℤ} (a : Digits (fan s) x.src (fee s n) f)
    (b : ∀ r, (f r).natAbs ≤ amplitude s) :
    Emit s x (tiny Unit) n (fun r _ => f r) :=
  .each (by rw [show Nat.card Unit = 1 by simp]; exact s.B_pos _) (fun _ => a) (fun _ => b)

lemma amplitude_pos (s : Scale) : 1 ≤ amplitude s := Nat.one_le_pow _ _ (by decide)

end SumProductProof.Second

end

