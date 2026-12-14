import CrossingProof.Greedy

/- Chapter 8. §8.3. Every attachment uses enough edges. The later of two centers had the chance to attach to the earlier one and therefore certifies their multiplicity is small. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator

variable {M Q : ℕ} {V : Type} [Fintype V] {G : Map V} {p : V → Fin M} {f : Fin M → Fin M}

lemma Rule.ok (h : Rule G p Q f) (i) (n : f i ≠ i) : Ok G p Q f i (f i) := by
  rcases h i with ⟨_,e⟩|⟨_,g,e,_⟩
  · exact (n e).elim
  rwa [e]

lemma Rule.skip (h : Rule G p Q f) (hq : 0 < Q) {i j} (a : f i = i) (b : f j = j)
    (z : Before j i (load G p Q j) (load G p Q i)) :
    64*Q*wt G p i j ≤ load G p Q i := by
  by_contra no
  have heavy : Heavy Q (load G p Q i) (wt G p i j) :=
    ⟨Nat.pos_of_ne_zero (fun e => by simp [e] at no),(not_le.mp no).le⟩
  obtain ⟨k,eq⟩ := targeted _ _ _ hq i j heavy
  rcases h i with ⟨none,_⟩ | ⟨l,ok,e,_⟩
  · apply none k
    rw [← eq]
    exact ⟨z,b,heavy⟩
  have first := ok.1
  rw [e.symm.trans a] at first
  unfold Before at first
  omega

lemma Rule.step (h : Rule G p Q f) (hq : 0 < Q) : Step G p Q f := by
  constructor
  · intro i
    by_cases n : f i = i
    · exact congrArg f n
    exact (h.ok i n).2.1
  · exact fun i n => (h.ok i n).2.2
  intro i j a b
  by_cases eq : i = j
  · simp [eq,wt]
  by_cases e : Before j i (load G p Q j) (load G p Q i)
  · exact h.skip hq a b e
  unfold Before at e
  rw [wt_symm]
  exact (h.skip hq b a (by unfold Before;omega)).trans (by omega)

end SumProductProof.Separator

end

