import CrossingProof.ReadCut

/- Chapter 8. §8.2. Compress the values carried by a cut by taking a signed spanning set of slices. This formulation follows the cut argument in OpenAI's Diagonal/PatchDecoder. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

open Crossing
variable {w s d : ℕ}
variable {l r : List (Fin s)} {τ : Bdy w s → ℤ}

def splice (l : List (Fin s)) (x y : Bdy w s) : Bdy w s :=
  fun i => if i ∈ l then x i else y i

@[simp] lemma splice_self (l : List (Fin s)) (x : Bdy w s) : splice l x x = x := by
  ext i <;> simp [splice]

lemma splice_append (l r : List (Fin s)) (x y z : Bdy w s) :
    splice l x (splice r y z) = splice (l++r) (splice l x y) z := by
  funext i
  simp only [splice,List.mem_append]
  split_ifs <;> tauto

lemma splice_comm (e : l.Disjoint r) (x y z : Bdy w s) :
    splice l x (splice r y z) = splice r y (splice l x z) := by
  funext i
  by_cases a : i ∈ l
  · simp [splice,a,show i ∉ r from e a]
  simp [splice,a]

def Spanned (τ : Bdy w s → ℤ) (d : ℕ) (l : List (Fin s)) : Prop :=
  ∃ a : Label d → Bdy w s, ∀ x, ∃ c : Label d → ℤ, (∀ i, |c i| ≤ 1) ∧
    ∀ y, τ (splice l x y) = ∑ i, τ (splice l (a i) y) * c i

def Thin (τ : Bdy w s → ℤ) (d : ℕ) (l : List (Fin s)) : Prop :=
  ∃ (a : Label d → Bdy w s) (M : Bdy w s → Label d → ℤ), Decoder l M ∧
    ∀ x y, τ (splice l x y) = ∑ i, τ (splice l (a i) y) * M x i

lemma Thin.leaf (i : Fin s) (h : Spanned τ d [i]) : Thin τ d [i] := by
  obtain ⟨a,u⟩ := h
  choose g hg eg using fun z => u (fun _ => z)
  refine ⟨a,_,Decoder.leaf i g hg,fun x y => ?_⟩
  have k : splice [i] (fun _ => x i) y = splice [i] x y := by
    funext j;by_cases b : j = i <;> simp [splice,b]
  rw [← k]
  exact eg _ _

lemma Spanned.pad {I : Type} [Fintype I] (a : I → Bdy w s) (b : Fintype.card I ≤ 2^d)
    (h : ∀ x, ∃ c : I → ℤ, (∀ i, |c i| ≤ 1) ∧
      ∀ y, τ (splice l x y) = ∑ i, τ (splice l (a i) y) * c i) : Spanned τ d l := by
  obtain ⟨e⟩ : Nonempty (I ↪ Label d) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Label] using b)
  refine ⟨Function.extend e a (fun _ => default),fun x => ?_⟩
  obtain ⟨c,hc,k⟩ := h x
  refine ⟨Function.extend e c 0,?_,?_⟩
  · intro j
    by_cases v : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := v
      rw [e.injective.extend_apply]
      exact hc i
    rw [Function.extend_apply' c _ _ v]
    simp
  intro y
  rw [k]
  exact Fintype.sum_of_injective e e.injective _ _
    (fun i hi => by rw [Function.extend_apply' c _ _ hi];simp)
    (fun i => by rw [e.injective.extend_apply,e.injective.extend_apply])

end SumProductProof.Patch

end

