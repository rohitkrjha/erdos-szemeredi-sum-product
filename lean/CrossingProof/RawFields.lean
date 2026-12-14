import CrossingProof.BasicCodes

/- Chapter 8. §8.5. Zero padding into a predetermined field. Projections recover every bit, including when the source alphabet is empty. -/
set_option autoImplicit false
set_option maxHeartbeats 1130000
noncomputable section
open Classical
namespace SumProductProof.Codec

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

variable (c : Codec α)

def patch (e : c.idx ↪ I) (x : α) : I → Bool :=
  Function.extend e (c.val x) (fun _ => false)

lemma patch_apply (e : c.idx ↪ I) (x : α) (i : c.idx) : c.patch e x (e i) = c.val x i :=
  e.injective.extend_apply ..

lemma patch_outside (e : c.idx ↪ I) (x : α) {i : I} (h : i ∉ Set.range e) :
    c.patch e x i = false := Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using h)

variable {c}
lemma patch_injective (e : c.idx ↪ I) : Function.Injective (c.patch e) := by
  intro a b h
  exact c.inj (funext fun i => by rw [← patch_apply _ e,h,patch_apply])

def intoFin (c : Codec α) {n : ℕ} (h : c.len ≤ n) : c.idx ↪ Fin n :=
  (Finite.equivFin c.idx).toEmbedding.trans (Fin.castLEEmb h)

lemma Easy.from_input (c : Codec α) (x : σ → α) : c.Easy w (c.ofFn x) k x :=
  fun i => .input ⟨i,rfl⟩

variable [Finite I] {x : σ → α}
lemma Easy.patch (a : c.Easy w S k x) (e : c.idx ↪ I) :
    (word I).Easy w S k (fun t => c.patch e (x t)) := by
  intro i
  change I at i
  by_cases h : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := h
    exact (a j).congr (fun t => (patch_apply _ _ _ _).symm)
  exact (Bit.const false).congr (fun _ => (patch_outside _ _ _ h).symm)
lemma Easy.of_patch {e : c.idx ↪ I}
    (a : (word I).Easy w S k (fun t => c.patch e (x t))) :
    c.Easy w S k x := fun i => (a (e i)).congr (fun _ => patch_apply _ _ _ _)

end SumProductProof.Codec

end

