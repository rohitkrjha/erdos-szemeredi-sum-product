import CrossingProof.WindowGlue

/- Chapter 8. §8.3. Characterization of a global flow as one admissible flow per part with opposite values along the wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1240000
noncomputable section
open Classical
namespace SumProductProof.Window

open SumProductProof.Map Function
variable {b : ℕ} {I : Type} {k : I → ℕ} (W : ∀ i, Window b (k i))
  (φ : (Σ i, Fin (k i)) → Σ i, Fin (k i)) (inv : Involutive φ)

variable (r : Fin b → Σ i, (W i).V)
  (each : ∀ j, ∃! v, terminals W v = some j) (hr : ∀ j, terminals W (r j) = some j)

include each hr
lemma off_boundary (i : I) (d : Dart (W i).V) :
    embedDart i d ∉ List.ofFn (fun j => (r j, (0 : Port))) ↔
      (d.2 = 0 → (W i).terminal d.1 = none) := by
  rw [List.mem_ofFn]
  rcases d with ⟨v,p⟩
  constructor
  · intro h e
    change p = 0 at e
    subst p
    change (W i).terminal v = none
    cases a : (W i).terminal v with
    | none => rfl
    | some j =>
      have k : r j = ⟨i,v⟩ := (each j).unique (hr j) a
      exact (h ⟨j,congrArg (fun x => (x,(0 : Port))) k⟩).elim
  rintro h ⟨j,e⟩
  have eq : r j = ⟨i,v⟩ := congrArg Prod.fst e
  have a : terminals W ⟨i,v⟩ = some j := eq ▸ hr j
  have bad := (h (congrArg Prod.snd e.symm)).symm.trans a
  cases bad

lemma flow_iff (u : Dart (Σ i, (W i).V) → Plane) (x : Fin b → Plane) :
    ((glue W φ inv).Flow (List.ofFn fun j => (r j,0)) u ∧ (fun j => u (r j,0)) = x) ↔
      ((∀ i, (W i).Admissible x (u ∘ embedDart (V:=fun i => (W i).V) i)) ∧
        ∀ s, u (embedStub W (φ s)) = -u (embedStub W s)) := by
  have off := off_boundary W r each hr
  constructor
  · rintro ⟨g,rfl⟩
    constructor
    · intro i
      refine ⟨fun v => g.sum ⟨i,v⟩,?_,?_⟩
      · intro d hd h
        rw [comp_apply,← flip_other W φ inv i d hd]
        exact g.neg _ ((off i d).mpr h)
      intro v j h
      have e : r j = ⟨i,v⟩ := (each j).unique (hr j) h
      rw [e]
      rfl
    rintro ⟨i,s⟩
    rw [← flip_stub W φ inv]
    refine g.neg _ ((off i ((W i).stub s)).mpr fun p => ?_)
    by_contra ne
    exact (W i).sep _ ne ⟨s,Prod.ext rfl p⟩
  rintro ⟨a,g⟩
  refine ⟨⟨fun v => (a v.1).sum v.2,?_⟩,funext fun j => (a _).val _ j (hr j)⟩
  refine Map.stub_cases (fun i => (W i).stub) ?_ ?_
  · intro s _
    rw [flip_stub]
    exact g s
  intro i d hd h
  rw [flip_other W φ inv i d hd]
  exact (a i).neg _ hd ((off i d).mp h)

end SumProductProof.Window

end

