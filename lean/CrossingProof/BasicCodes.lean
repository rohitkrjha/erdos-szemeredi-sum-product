import CrossingProof.FinCheck

/- Chapter 8. §8.5. Binary flags, restriction, changes of type and projection to the underlying object. -/
set_option autoImplicit false
set_option maxHeartbeats 1130000
noncomputable section
open Classical
namespace SumProductProof.Codec

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

def bool : Codec Bool where
  idx := Unit
  val b _ := b
  inj _ _ h := congrFun h ()

lemma easy_bool_iff {x : σ → Bool} : bool.Easy w S k x ↔ Bit w S k x :=
  ⟨fun h => h (), fun h _ => h⟩

@[simp] lemma len_bool : bool.len = 1 := by simp [len,bool]

lemma fast_bool : bool.Fast w 1 where
  len_le := len_bool.le
  test := (Test.const True).congr fun f =>
    ⟨fun _ => ⟨f (),funext fun _ => rfl⟩,fun _ => trivial⟩

variable (c : Codec α)
def restrict (g : β → α) (h : Function.Injective g) : Codec β :=
  { idx := c.idx, val := c.val ∘ g, inj := c.inj.comp h }
def subtype (P : α → Prop) : Codec (Subtype P) := c.restrict _ Subtype.val_injective
def equiv (e : β ≃ α) : Codec β := c.restrict _ e.injective

variable {c} {d : Codec β}
lemma easy_restrict_iff {g : β → α} {h : Function.Injective g} {u : σ → β} :
    (c.restrict g h).Easy w S k u ↔ c.Easy w S k (fun s => g (u s)) := Iff.rfl
lemma easy_equiv_iff {e : β ≃ α} {u : σ → β} :
    (c.equiv e).Easy w S k u ↔ c.Easy w S k (fun s => e (u s)) := Iff.rfl
lemma easy_subtype_iff {P : α → Prop} {u : σ → Subtype P} :
    (c.subtype P).Easy w S k u ↔ c.Easy w S k (fun s => (u s).val) := Iff.rfl
lemma Easy.val {P : α → Prop} {u : σ → Subtype P} (h : (c.subtype P).Easy w S k u) :
    c.Easy w S k (fun s => (u s).val) := h
lemma easy_prod_iff {u : σ → α × β} : (c.prod d).Easy w S k u ↔
    c.Easy w S k (fun s => (u s).1) ∧ d.Easy w S k (fun s => (u s).2) :=
  ⟨fun h => ⟨h.fst,h.snd⟩,fun h => h.1.prod h.2⟩
lemma easy_pi_iff [Finite I] {B : I → Type} {q : ∀ i, Codec (B i)} {u : σ → ∀ i, B i} :
    (pi q).Easy w S k u ↔ ∀ i, (q i).Easy w S k (fun s => u s i) :=
  ⟨fun h i => h.apply i,fun h => Easy.pi h⟩

lemma Fast.equiv (h : c.Fast w k) (e : β ≃ α) : (c.equiv e).Fast w k := by
  refine ⟨h.len_le,h.test.congr fun f => ?_⟩
  change f ∈ Set.range c.val ↔ f ∈ Set.range (c.val ∘ e)
  rw [Set.range_comp,e.surjective.range_eq,Set.image_univ]

end SumProductProof.Codec

end

