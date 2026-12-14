import CrossingProof.OptionBits

/- Chapter 8. §8.5. Projection and exact recognition of disjoint tagged records. -/
set_option autoImplicit false
set_option maxHeartbeats 1130000
noncomputable section
open Classical
namespace SumProductProof.Codec

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

variable {c : Codec α} {d : Codec β} {z : σ → α ⊕ β}

lemma Easy.inl {x : σ → α} (h : c.Easy w S k x) :
    (c.sum d).Easy w S k (fun t => Sum.inl (x t)) :=
  h.some.prod (Easy.const (c:=d.option) none)
lemma Easy.inr {x : σ → β} (h : d.Easy w S k x) :
    (c.sum d).Easy w S k (fun t => Sum.inr (x t)) :=
  (Easy.const (c:=c.option) none).prod h.some

lemma Easy.getLeft? (h : (c.sum d).Easy w S k z) :
    c.option.Easy w S k (fun t => (z t).getLeft?) := (easy_restrict_iff.mp h).fst
lemma Easy.getRight? (h : (c.sum d).Easy w S k z) :
    d.option.Easy w S k (fun t => (z t).getRight?) := (easy_restrict_iff.mp h).snd
lemma Easy.isLeft (h : (c.sum d).Easy w S k z) :
    Bit w S k (fun t => (z t).isLeft) :=
  h.getLeft?.isSome.congr (fun t => by cases z t <;> rfl)
lemma Easy.isRight (h : (c.sum d).Easy w S k z) :
    Bit w S k (fun t => (z t).isRight) :=
  h.getRight?.isSome.congr (fun t => by cases z t <;> rfl)

lemma Fast.sum (a : c.Fast w k) (b : d.Fast w l) : (c.sum d).Fast w (3*(k+l)+5) := by
  have z := Easy.id (w:=w) (k:=0) (c.option.prod d.option)
  refine ((a.option.prod b.option).restrict (l:=1) ?_).mono (by omega)
  refine (z.fst.isSome.map₂ z.snd.isSome (· != ·)).test.congr ?_
  rintro ⟨_|x,_|y⟩
  · exact iff_of_false (by intro h; cases h) (by rintro ⟨_|_,e⟩ <;> cases e)
  · exact iff_of_true rfl ⟨Sum.inr y,rfl⟩
  · exact iff_of_true rfl ⟨Sum.inl x,rfl⟩
  · exact iff_of_false (by intro h; cases h) (by rintro ⟨_|_,e⟩ <;> cases e)

end SumProductProof.Codec

end

