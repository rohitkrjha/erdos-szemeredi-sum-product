import CrossingProof.WindowPorts

/- Chapter 8. §8.4. Restrict a balanced multiset to both signs of a recognizable class of sockets. Pull it back to the boundary using the embedding of exterior ports. -/
set_option autoImplicit false
set_option maxHeartbeats 1120000
noncomputable section
open Classical
namespace SumProductProof.Window

open Function Map
variable {I K : Type} {b : ℕ} {k : I → ℕ} (w : ∀ i, Window b (k i))

lemma stub_bijective {p : Dart (Vert w) → Prop}
    (h : ∀ i d, p (inc w i d) ↔ d ∈ Set.range (w i).stub) :
    ∃ e : Stubs k ≃ Subtype p, ∀ s, (e s).val = embedStub w s := by
  let a : Stubs k → Subtype p := fun s =>
    ⟨embedStub w s,(h _ _).mpr (Set.mem_range_self _)⟩
  have i : Injective a := fun _ _ e => embedStub_injective w (congrArg Subtype.val e)
  have o : Surjective a := by
    rintro ⟨⟨⟨j,u⟩,t⟩,m⟩
    obtain ⟨x,e⟩ := (h j (u,t)).mp m
    exact ⟨⟨j,x⟩,Subtype.ext (congrArg (inc w j) e)⟩
  exact ⟨Equiv.ofBijective a ⟨i,o⟩,fun _ => rfl⟩

lemma inBal_boundary [Finite I] {s : Dart (Vert w) → Socket K}
    (p : Socket K → Prop) (hp : ∀ c, p c.swap ↔ p c)
    (h : ∀ i d, p (s (inc w i d)) ↔ d ∈ Set.range (w i).stub)
    (hb : InBal (Multiset.tab s)) : InBal (Multiset.tab (s ∘ embedStub w)) := by
  obtain ⟨e,l⟩ := stub_bijective w (p:=p ∘ s) h
  have a := hb.filter p hp
  rw [Multiset.filter_tab] at a
  refine Eq.mpr (congrArg InBal (Multiset.tab_eq_iff.mpr ⟨e,?_⟩)) a
  exact fun j => congrArg s (l j).symm

end SumProductProof.Window

end

