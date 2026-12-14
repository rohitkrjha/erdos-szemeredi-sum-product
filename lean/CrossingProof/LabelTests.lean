import CrossingProof.Reindex
import CrossingProof.TruthTests

/- Chapter 8. §8.3. Tests on words, projections and equality, with explicit accumulated size. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}
variable {c : Codec α} {d : Codec β} {x y : σ → α}

lemma Bit.comp {a : α → Bool} (h : Bit w c.src k a) (g : c.Easy w S l x) :
    Bit w S (c.len*l + k) (fun s => a (x s)) := by
  have b := h.pull x
  rw [Codec.pull_src] at b
  exact b.after g.make
lemma Test.comp {p : α → Prop} (h : Test w c.src k p) (g : c.Easy w S l x) :
    Test w S (c.len*l+k) (fun s => p (x s)) := Bit.comp h g
lemma Codec.Easy.comp {u : α → β} (h : d.Easy w c.src k u) (g : c.Easy w S l x) :
    d.Easy w S (c.len*l+k) (fun s => u (x s)) := fun i => (h i).comp g

lemma Test.comp_word [Finite I] {p : (I → Bool) → Prop} {f : σ → I → Bool}
    (h : Test w (coords I) k p) (g : ∀ i, Bit w S l (fun s => f s i)) :
    Test w S (Nat.card I*l+k) (fun s => p (f s)) := h.comp (c:=Codec.word I) g

namespace Codec
lemma Easy.eq (h : c.Easy w S k x) (g : c.Easy w S l y) :
    Test w S (c.len*(k+l+2)) (fun s => x s = y s) :=
  (Test.all (fun i => (h i).eq (g i))).congr fun _ =>
    ⟨fun e => c.inj (funext e),fun e i => congrArg (fun z => c.val z i) e⟩

lemma Easy.eq_const (h : c.Easy w S k x) (a : α) :
    Test w S (c.len*(k+2)) (fun s => x s = a) := h.eq (.const (k:=0) a)
lemma Easy.ite {P : σ → Prop} [DecidablePred P] (h : Test w S k P)
    (g : c.Easy w S l x) (u : c.Easy w S m y) :
    c.Easy w S (k+l+m+1) (fun s => if P s then x s else y s) := by
  intro i
  exact (Bit.ite h (g i) (u i)).congr (by intro s; by_cases hs : P s <;> simp [hs])

lemma Fast.check (h : c.Fast w k) (u : σ → c.idx → Bool)
    (g : ∀ i, Bit w S l (u · i)) : Test w S (c.len*l+k) (fun s => u s ∈ Set.range c.val) :=
  h.test.comp_word g
lemma Fast.check_input (h : c.Fast w k) (u : σ → c.idx → Bool)
    (g : ∀ i, Bit w S 0 (u · i)) : Test w S k (fun s => u s ∈ Set.range c.val) := by
  simpa using h.check u g
lemma fast_word (I : Type) [Finite I] : (word I).Fast w (Nat.card I) :=
  ⟨le_rfl,(Test.const True).congr fun u => ⟨fun _ => ⟨u,rfl⟩,fun _ => trivial⟩⟩
end Codec

end SumProductProof

end

