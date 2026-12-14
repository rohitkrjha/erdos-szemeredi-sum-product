import CrossingProof.JoinLists

/- Chapter 8. §8.7. On a tagged source the output list of the unused branch carries absent destinations and zero amounts. This treats absent branches even when their alphabets are empty. -/
set_option autoImplicit false
set_option maxHeartbeats 1620000
noncomputable section
open Classical
namespace SumProductProof.Second

open Codec Soup
variable {s : Scale} {X Y C D I : Type} {n m : ℕ}
  {x : Codec X} {y : Codec Y} {c : Codec C} {d : Codec D}

namespace Emit
lemma optional {f : X → C → ℤ} (a : Emit s x c n f) {u : Y → Option X}
    (p : x.option.Easy (fan s) y.src 0 u) :
    Emit s y c (n+1) (fun r => (u r).elim 0 f) := by
  obtain ⟨v,h⟩ := a
  refine ⟨⟨v.I,v.count.trans (room_le s (by omega)),
    fun i r => (u r).elim none (v.dest i),fun i r => (u r).elim 0 (v.value i),
    fun i => (optional_field (v.access i) p none).mono (fee_succ s n),
    fun i => (optional_digits (v.digits i) p 0).mono (fee_succ s n),?_⟩,?_⟩
  · intro i r
    cases u r with
    | none => exact Nat.zero_le _
    | some t => exact v.bound i t
  intro r
  simp only [Channels.net]
  cases u r with
  | none => simp [give]
  | some t => exact h t

lemma choice {f : X → C → ℤ} {g : Y → C → ℤ} (a : Emit s x c n f) (b : Emit s y c m g) :
    Emit s (x.sum y) c (max (n+1) (m+1)+1) (Sum.elim f g) := by
  have e := Easy.id (w:=fan s) (k:=0) (x.sum y)
  have q := (a.optional e.getLeft?).add (b.optional e.getRight?)
  have eq : Sum.elim f g = fun r : X ⊕ Y =>
      r.getLeft?.elim 0 f + r.getRight?.elim 0 g := by
    funext r
    cases r <;> simp
  rw [eq]
  exact q
end Emit

end SumProductProof.Second

end

