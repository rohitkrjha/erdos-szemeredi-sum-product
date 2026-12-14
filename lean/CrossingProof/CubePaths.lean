import CrossingProof.CubeCode

/- Chapter 8. §8.5. Replace the address bits one at a time. A predicate that propagates across each edge holds over the full cube, ensuring global agreement of the branch. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof.Scale

variable (s : Scale)

lemma neighbor_induct {P : s.pid → Prop} (p : s.pid) (hp : P p)
    (step : ∀ t d, P t → P (s.neighbor t d)) : ∀ q, P q := by
  intro q
  let mix (a : Finset (Fin s.L)) : s.pid := fun j => if j ∈ a then q j else p j
  have build (a) : P (mix a) := by
    induction a using Finset.induction_on with
    | empty => simpa [mix] using hp
    | insert i a ni ih =>
      by_cases e : p i = q i
      · have h : mix (insert i a) = mix a := by
          funext j
          by_cases z : j = i <;> simp [mix,z,e]
        exact h.symm ▸ ih
      have h : mix (insert i a) = s.neighbor (mix a) i := by
        funext j
        by_cases z : j = i
        · subst j
          have r : q i = !(p i) := by cases u : p i <;> cases v : q i <;> simp_all
          simp [mix,neighbor,r,ni]
        simp [mix,neighbor,z]
      rw [h]
      exact step _ _ ih
  simpa [mix] using build Finset.univ

lemma easy_neighbor {σ : Type} {w k : ℕ} {D : Signals σ} {p : σ → s.pid}
    (a : s.pidCodec.Easy w D k p) (i : Fin s.L) :
    s.pidCodec.Easy w D (k+1) (fun t => s.neighbor (p t) i) := by
  intro j
  change Fin s.L at j
  change Bit _ _ _ (fun t => if j = i then !(p t i) else p t j)
  split
  · exact (a i).not
  · exact (a j).mono (Nat.le_succ _)

end SumProductProof.Scale

end

