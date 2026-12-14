import CrossingProof.TaggedWords
import CrossingProof.SignedTotals

/- Chapter 8. §8.7. A padded slot exposes ordinary data only on occupied positions. The circuit extension can take arbitrary values off the code image before the presence bit selects a default. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Classical
namespace SumProductProof.Second

variable {σ α β : Type} {S : Signals σ} {w k : ℕ} {c : Codec α} {d : Codec β} {x : σ → Option α}

lemma on_ready {f : α → Bool} (b : Bit w c.src k f)
    (a : c.option.Easy w S 0 x) {g : Option α → Bool}
    (e : ∀ r, g (some r) = f r) : Bit w S (k+1) (fun t => g (x t)) := by
  obtain ⟨p,pc,hp⟩ := b.extend_src
  let r (t : σ) (i : c.idx) := c.option.val (x t) (.inr i)
  have u : (Codec.word c.idx).Easy w S 0 r := fun i => a (.inr i)
  have v := Bit.comp (c:=Codec.word c.idx) pc u
  rw [Nat.mul_zero,Nat.zero_add] at v
  have u' := Bit.ite a.isSome.test v (Bit.const (k:=0) (g none))
  rw [Nat.zero_add] at u'
  refine u'.congr ?_
  intro t
  unfold r
  cases x t with
  | none => rfl
  | some z =>
    change (if true = true then p (c.val z) else _) = g (some z)
    simp only [ite_true,hp,e]

lemma optional_digits {f : α → ℤ} (b : Digits w c.src k f)
    (a : c.option.Easy w S 0 x) (z : ℤ) :
    Digits w S (k+1) (fun t => (x t).elim z f) :=
  fun i => on_ready (b i) a (g:=fun u => (u.elim z f).testBit i) (fun _ => rfl)

lemma optional_field {f : α → β} (b : d.Easy w c.src k f)
    (a : c.option.Easy w S 0 x) (z : β) :
    d.Easy w S (k+1) (fun t => (x t).elim z f) :=
  fun i => on_ready (b i) a (g:=fun u => d.val (u.elim z f) i) (fun _ => rfl)

end SumProductProof.Second

end

