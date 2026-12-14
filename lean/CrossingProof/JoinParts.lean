import CrossingProof.Ports

/- Chapter 8. §8.3. Join disjoint parts using an involution on their exposed ports. Internal edges are left unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map

open Function
variable {I : Type} {V B : I → Type} (G : ∀ i, Map (V i))
  (stub : ∀ i, B i → Dart (V i)) (inj : ∀ i, Injective (stub i))
  (fixed : ∀ i s, (G i).flip (stub i s) = stub i s) (φ : Sigma B → Sigma B)
  (inv : Involutive φ)

abbrev embedDart (i : I) : Dart (V i) → Dart (Sigma V) := onDart (Sigma.mk i)
def embedStub (s : Sigma B) : Dart (Sigma V) := embedDart s.1 (stub s.1 s.2)
lemma dart_cases {P : Dart (Sigma V) → Prop} (h : ∀ i d, P (embedDart i d)) : ∀ d, P d :=
  fun ⟨⟨i,v⟩,p⟩ => h i (v,p)
lemma stub_cases {P : Dart (Sigma V) → Prop} (a : ∀ s, P (embedStub stub s))
    (g : ∀ i d, d ∉ Set.range (stub i) → P (embedDart i d)) : ∀ d, P d := by
  refine dart_cases fun i d => ?_
  by_cases e : d ∈ Set.range (stub i)
  · obtain ⟨s,rfl⟩ := e
    exact a ⟨i,s⟩
  exact g i d e

def routeDart (i : I) (d : Dart (V i)) : Dart (Sigma V) :=
  if h : d ∈ Set.range (stub i) then embedStub stub (φ ⟨i,h.choose⟩)
  else embedDart i ((G i).flip d)
def joinFlip (d : Dart (Sigma V)) := routeDart G stub φ d.1.1 (d.1.2,d.2)
include inj in
lemma joinFlip_stub (s : Sigma B) : joinFlip G stub φ (embedStub stub s) = embedStub stub (φ s) := by
  rcases s with ⟨i,x⟩
  change routeDart G stub φ i (stub i x) = _
  have mem := Set.mem_range_self (f:=stub i) x
  rw [routeDart,dite_eq_left mem,inj i mem.choose_spec]
lemma joinFlip_other (i : I) (d : Dart (V i)) (h : d ∉ Set.range (stub i)) :
    joinFlip G stub φ (embedDart i d) = embedDart i ((G i).flip d) := dite_eq_right h

def join : Map (Sigma V) where
  flip := joinFlip G stub φ
  involutive := by
    refine stub_cases stub ?_ ?_
    · intro s
      rw [joinFlip_stub G stub inj,joinFlip_stub G stub inj,inv s]
    · intro i d h
      have out : (G i).flip d ∉ Set.range (stub i) := by
        rintro ⟨s,e⟩
        exact h ⟨s,(G i).involutive.injective ((fixed i s).trans e)⟩
      rw [joinFlip_other G stub φ i d h,joinFlip_other G stub φ i _ out,flip_flip]

lemma join_flip_stub (s : Sigma B) :
    (join G stub inj fixed φ inv).flip (embedStub stub s) = embedStub stub (φ s) :=
  joinFlip_stub G stub inj φ s
lemma join_flip_other (i : I) (d : Dart (V i)) (h : d ∉ Set.range (stub i)) :
    (join G stub inj fixed φ inv).flip (embedDart i d) = embedDart i ((G i).flip d) :=
  joinFlip_other G stub φ i d h

end SumProductProof.Map

end

