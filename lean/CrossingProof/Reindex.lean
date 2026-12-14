import CrossingProof.BitCost
import CrossingProof.BinaryLabels

/- Chapter 8. §8.3. Pulling a circuit along a map on its set of inputs preserves every gate and its arity. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}
variable {c : Codec α} {d : Codec β} {x y : σ → α}

def Signals.pull (A : Signals σ) (u : τ → σ) : Signals τ := (· ∘ u) '' A
lemma Signals.available_pull (A : Signals σ) (u : τ → σ) :
    available (A.pull u) = (available A).pull u := by
  rw [available,available,Signals.pull,Signals.pull,Set.image_union,← Set.range_comp]
  rfl
lemma Signals.pull_range (a : I → σ → Bool) (u : τ → σ) :
    Signals.pull (Set.range a) u = Set.range (fun i => a i ∘ u) := by
  rw [Signals.pull,← Set.range_comp]
  rfl
lemma Codec.pull_src (c : Codec α) (u : τ → α) : c.src.pull u = c.ofFn u :=
  Signals.pull_range .. 

lemma Makes.pull (h : Makes w S k D) (u : τ → σ) : Makes w (S.pull u) k (D.pull u) := by
  induction h with
  | stop s =>
    apply stop
    rw [Signals.available_pull]
    exact Set.image_mono s
  | step ar a ha f _ ih =>
    have ainsert (x : σ → Bool) (A : Signals σ) :
        Signals.pull (insert x A) u = insert (x ∘ u) (A.pull u) := Set.image_insert_eq
    rw [ainsert] at ih
    apply step ar (fun i => a i ∘ u) _ f ih
    rw [Signals.available_pull]
    exact fun i => ⟨a i,ha i,rfl⟩

lemma Bit.pull {b : σ → Bool} (h : Bit w S k b) (u : τ → σ) :
    Bit w (S.pull u) k (fun t => b (u t)) :=
  (Makes.pull h u).bit ⟨b,rfl,rfl⟩
lemma Test.pull {P : σ → Prop} (h : Test w S k P) (u : τ → σ) :
    Test w (S.pull u) k (fun t => P (u t)) := Bit.pull h u
lemma Codec.Easy.pull (h : c.Easy w S k x) (u : τ → σ) :
    c.Easy w (S.pull u) k (fun t => x (u t)) := fun i => (h i).pull u

lemma Bit.src (c : Codec α) (i : c.idx) : Bit w c.src k (fun s => c.val s i) := input ⟨i,rfl⟩

namespace Codec.Easy
lemma mono (h : c.Easy w S k x) (e : k ≤ l) : c.Easy w S l x := fun i => (h i).mono e
lemma widen (h : c.Easy w S k x) (e : w ≤ l) : c.Easy l S k x := fun i => (h i).widen e
lemma more (h : c.Easy w S k x) (e : S ⊆ D) : c.Easy w D k x := fun i => (h i).more e
lemma const (a : α) : c.Easy w S k (fun _ => a) := fun _ => Bit.const _
lemma congr (h : c.Easy w S k x) (e : ∀ s, x s = y s) : c.Easy w S k y := (funext e : x = y) ▸ h
lemma after (h : c.Easy w D k x) (u : Makes w S l D) : c.Easy w S (l+k) x :=
  fun i => (h i).after u
lemma make (h : c.Easy w S k x) : Makes w S (c.len*k) (c.ofFn x) := Makes.range h
lemma id (c : Codec α) : c.Easy w c.src k _root_.id := Bit.src c
end Codec.Easy

lemma Codec.Fast.mono (h : c.Fast w k) (e : k ≤ l) : c.Fast w l :=
  ⟨h.len_le.trans e,h.test.mono e⟩
lemma Codec.Fast.widen (h : c.Fast w k) (e : w ≤ l) : c.Fast l k :=
  ⟨h.len_le,h.test.widen e⟩

end SumProductProof

end

