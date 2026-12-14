import CrossingProof.WindowGlue
import CrossingProof.PortCounts

/- Chapter 8. §8.4. Inside colors match along all internal edges. On a family of glued windows matching is equivalent to this local condition together with matching on the wiring. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

open Function Map
variable {I K : Type} {b n : ℕ}

def Fits (φ : I → I) (s : I → Socket K) := ∀ i, s (φ i) = (s i).swap

namespace Window
variable (A : Window b n)

def Inside (s : Dart A.V → Socket K) :=
  ∀ d, d ∉ Set.range A.stub → s (A.G.flip d) = (s d).swap

lemma dart_cases {P : Dart A.V → Prop} (a : ∀ j, P (A.stub j))
    (g : ∀ d, d ∉ Set.range A.stub → P d) : ∀ d, P d :=
  fun d => by
    by_cases e : d ∈ Set.range A.stub
    · obtain ⟨j,rfl⟩ := e
      exact a j
    exact g d e

lemma flip_out {d : Dart A.V} (a : d ∉ Set.range A.stub) : A.G.flip d ∉ Set.range A.stub := by
  rintro ⟨s,e⟩
  exact a ⟨s,by simpa [A.fixed] using congrArg A.G.flip e⟩

abbrev Stubs (k : I → ℕ) := Σ i, Fin (k i)
variable {k : I → ℕ} (w : ∀ i, Window b (k i))

abbrev Vert := Σ i, (w i).V
abbrev inc (i : I) : Dart (w i).V → Dart (Vert w) := embedDart (V:=fun i => (w i).V) i

lemma embedStub_injective : Injective (embedStub w) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have a : i = j := congrArg (fun x => x.1.1) h
  subst j
  apply congrArg (Sigma.mk i)
  apply (w i).inj
  have hu := congrArg Prod.snd h
  have he := congrArg Prod.fst h
  exact Prod.ext (eq_of_heq (Sigma.mk.inj he).2) hu

lemma match_glue_iff (φ : Stubs k → Stubs k) (inv : Involutive φ)
    (s : Dart (Vert w) → Socket K) :
    (glue w φ inv).Match s ↔
      (∀ i, (w i).Inside (s ∘ inc w i)) ∧ Fits φ (s ∘ embedStub w) := by
  constructor
  · intro m
    refine ⟨fun i d h => ?_,fun x => ?_⟩
    · have e := m (inc w i d)
      unfold inc at e
      rw [flip_other w φ inv i d h] at e
      exact e
    have e := m (embedStub w x)
    rw [flip_stub] at e
    exact e
  rintro ⟨h,a⟩
  refine Map.stub_cases (fun i => (w i).stub) ?_ ?_
  · intro x
    rw [flip_stub]
    exact a x
  intro i d g
  rw [flip_other _ _ _ _ _ g]
  exact h i d g
end Window

end SumProductProof

end

