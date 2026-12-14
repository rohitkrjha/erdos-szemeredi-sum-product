import CrossingProof.BookGate

/- Chapter 8. §8.5. Compile any gate derivation into a padded list with a unique trace. Induction introduces one predecessor for the head gate and renumbers the remaining references. -/
set_option autoImplicit false
set_option maxHeartbeats 1620000
noncomputable section
open Classical
namespace SumProductProof.CircuitBook

variable {I J σ τ : Type} {k q w : ℕ}

variable {S D : Signals σ}

lemma inlet_of {a : σ → Bool} {x : σ → I → Bool}
    (s : ∀ u ∈ S, ∃ i, ∀ t, x t i = u t) (h : a ∈ available S) :
    ∃ i : I ⊕ Bool, ∀ t, Sum.elim (x t) id i = a t := by
  rcases h with e|⟨c,rfl⟩
  · obtain ⟨i,hi⟩ := s _ e
    exact ⟨.inl i,hi⟩
  · exact ⟨.inr c,fun _ => rfl⟩

lemma padded_gate {n : ℕ} (le : n ≤ q) (a : Fin n → σ → Bool) (g : Read n → Bool)
    (read : ∀ i, a i ∈ available S) {x : σ → I → Bool}
    (s : ∀ u ∈ S, ∃ i, ∀ t, x t i = u t) :
    ∃ (p : Fin q → I ⊕ Bool) (f : Read q → Bool),
      ∀ t, f (fun j => Sum.elim (x t) id (p j)) = g (a · t) := by
  choose u hu using fun i => inlet_of s (read i)
  let e := Fin.castLEEmb le
  let p := Function.extend e u (fun _ => .inr false)
  refine ⟨p,fun v => g (v ∘ e),fun t => congrArg g (funext fun i => ?_)⟩
  change Sum.elim (x t) id (p (e i)) = _
  rw [show p (e i) = u i from e.injective.extend_apply ..,hu]

lemma compile (wq : max 4 w ≤ q) (h : Makes w S k D) {x : σ → I → Bool}
    (s : ∀ u ∈ S, ∃ i, ∀ t, x t i = u t) :
    ∃ (b : Book I k q) (v : σ → Fin k → Bool),
      (∀ t y, b.Check (x t) y ↔ v t = y) ∧
      ∀ u ∈ D, ∃ i, ∀ t, fetch (x t) (v t) i = u t := by
  induction h generalizing I with
  | stop sub =>
    refine ⟨blank ..,fun _ _ => false,fun _ _ => blank_check ..,fun u hu => ?_⟩
    obtain ⟨i,a⟩ := inlet_of s (sub hu)
    cases i with
    | inl i => exact ⟨.inl i,a⟩
    | inr c => exact ⟨.inr (.inr c),a⟩
  | @step S k D n ar a read g _ ih =>
    obtain ⟨p,f,eq⟩ := padded_gate (ar.trans wq) a g read s
    let t0 (t : σ) := g (a · t)
    let z (t : σ) (j : Option I) := j.elim (t0 t) (x t)
    have fresh : ∀ u ∈ insert t0 S, ∃ i, ∀ t, z t i = u t := by
      rintro _ (rfl|hu)
      · exact ⟨none,fun _ => rfl⟩
      obtain ⟨i,hi⟩ := s _ hu
      exact ⟨some i,hi⟩
    obtain ⟨b,v,hb,hv⟩ := ih fresh
    refine ⟨addGate p f b,fun t => Fin.cons (t0 t) (v t),?_,?_⟩
    · intro t y
      rw [add_check,eq]
      change t0 t = y 0 ∧ _ ↔ _
      constructor
      · rintro ⟨e,r⟩
        rw [← e] at r
        change Fin.cons (t0 t) (v t) = y
        rw [(hb t _).mp r,e]
        exact Fin.cons_self_tail y
      · rintro rfl
        simp only [Fin.cons_zero,Fin.cons_succ,true_and]
        exact (hb t (v t)).mpr rfl
    · intro u hu
      obtain ⟨j,hj⟩ := hv u hu
      refine ⟨carry j,fun t => ?_⟩
      rw [carry_fetch]
      simp only [Fin.cons_zero,Fin.cons_succ]
      exact hj t

end SumProductProof.CircuitBook

end

