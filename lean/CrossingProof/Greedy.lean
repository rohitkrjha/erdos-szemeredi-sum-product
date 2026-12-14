import CrossingProof.Priorities
import CrossingProof.Coverage
import CrossingProof.BlockLoad

/- Chapter 8. §8.3. The choice at a key uses center decisions only at strictly earlier keys, so the simultaneous equations have a unique solution. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator

variable {M : ℕ} {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)

def targets (i : Fin M) := quantile (wt G p i) i

def Heavy (Q u n : ℕ) := 0 < n ∧ u ≤ 64*Q*n

def Ok (f : Fin M → Fin M) (i j : Fin M) :=
  Before j i (load G p Q j) (load G p Q i) ∧ f j = j ∧ Heavy Q (load G p Q i) (wt G p i j)

def Rule (f : Fin M → Fin M) :=
  ∀ i, Pick i (targets G p i) (load G p Q ∘ targets G p i)
    (fun k => Ok G p Q f i (targets G p i k)) (f i)

lemma rule : ∃! f, Rule G p Q f := by
  cases isEmpty_or_nonempty (Fin M) with
  | inl h => exact ⟨id,fun i => isEmptyElim i,fun _ _ => Subsingleton.elim ..⟩
  | inr e =>
    let q := targets G p
    let u i := load G p Q ∘ q i
    let P f i k := Ok G p Q f i (q i k)
    let F f i := (pick i (q i) (u i) (P f i)).exists.choose
    have value f i : Pick i (q i) (u i) (P f i) (F f i) := (pick ..).exists.choose_spec
    have dep i (f g : Fin M → Fin M) (a : ∀ j, Before j i (load G p Q j) (load G p Q i) → f j = g j) :
        F f i = F g i := by
      have eq : P f i = P g i := by
        funext k
        unfold P Ok
        apply propext
        apply and_congr_right
        intro earlier
        rw [a _ earlier]
      apply (pick i (q i) (u i) (P f i)).unique (value f i)
      rw [eq]
      exact value g i
    obtain ⟨f,ok,unique⟩ := triangular (before_wf id (load G p Q)) F dep
    refine ⟨f,fun i => ?_,fun g h => unique g (fun i => (pick ..).unique (h i) (value g i))⟩
    rw [ok i]
    exact value f i

lemma targeted (hq : 0 < Q) (i j : Fin M)
    (h : Heavy Q (load G p Q i) (wt G p i j)) : ∃ k, j = targets G p i k := by
  apply heavy_quantile _ _ _ h.1
  apply Nat.le_of_mul_le_mul_left _ hq
  rw [mul_left_comm Q 64,← mul_assoc]
  exact (Nat.le_add_right ..).trans h.2

end SumProductProof.Separator

end

