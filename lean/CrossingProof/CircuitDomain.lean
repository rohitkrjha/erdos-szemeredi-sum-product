import CrossingProof.RawFields

/- Chapter 8. §8.5. Extend all the wires of a circuit off a promised input domain together. The cost stays the same even when many output bits share gates. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

lemma Makes.extend {f : σ → τ} {T : Signals τ} (h : Makes w S k D)
    (read : S ⊆ T.pull f) : ∃ U, Makes w T k U ∧ D ⊆ U.pull f := by
  have ext {W : Signals σ} {V : Signals τ} (a : W ⊆ V.pull f) :
      available W ⊆ (available V).pull f := by
    rw [← Signals.available_pull]
    exact available_sup (a.trans Set.subset_union_left)
  induction h generalizing T with
  | stop e => exact ⟨available T,.stop (Set.Subset.refl _), e.trans (ext read)⟩
  | @step S _ _ _ ar a ha g _ ih =>
    choose v hv eq using fun i => ext read (ha i)
    let u (t : τ) := g (v · t)
    have r : insert (fun s => g (a · s)) S ⊆ (insert u T).pull f := by
      rw [Signals.pull,Set.image_insert_eq]
      refine Set.insert_subset ?_ (read.trans (Set.subset_insert ..))
      exact .inl (funext fun s => congrArg g (funext fun i => (congrFun (eq i) s).symm))
    obtain ⟨W,gen,sub⟩ := ih r
    exact ⟨W,step ar v hv g gen,sub⟩

lemma Bit.extend {f : τ → σ} {b : τ → Bool} (h : Bit w (S.pull f) k b) :
    ∃ a, Bit w S k a ∧ ∀ t, a (f t) = b t := by
  obtain ⟨_,g,u⟩ := Makes.extend h (Set.Subset.refl _)
  obtain ⟨a,ha,e⟩ := u (Set.mem_singleton b)
  exact ⟨a,g.bit ha,congrFun e⟩

lemma Test.extend {f : τ → σ} {P : τ → Prop} (h : Test w (S.pull f) k P) :
    ∃ Q, Test w S k Q ∧ ∀ t, Q (f t) ↔ P t := by
  obtain ⟨a,g,b⟩ := h.bit.extend
  exact ⟨_,g.test,fun t => by simp [b]⟩

lemma coords_pull_val (c : Codec α) : (coords c.idx).pull c.val = c.src := Signals.pull_range ..

lemma Bit.extend_src {c : Codec α} {b : α → Bool} (h : Bit w c.src k b) :
    ∃ a, Bit w (coords c.idx) k a ∧ ∀ t, a (c.val t) = b t :=
  Bit.extend (by rwa [coords_pull_val])

lemma Test.extend_src {c : Codec α} {P : α → Prop} (h : Test w c.src k P) :
    ∃ Q, Test w (coords c.idx) k Q ∧ ∀ t, Q (c.val t) ↔ P t :=
  Test.extend (by rwa [coords_pull_val])

lemma Codec.Easy.decoder {c : Codec α} {d : Codec β} {f : α → β}
    (h : c.Easy w (d.ofFn f) k _root_.id) :
    ∃ u : β → c.idx → Bool, (word _).Easy w d.src k u ∧ ∀ t, u (f t) = c.val t := by
  rw [← d.pull_src] at h
  choose a g b using fun i => (h i).extend
  exact ⟨fun t i => a i t,g,fun t => funext fun i => b i t⟩

end SumProductProof

end

