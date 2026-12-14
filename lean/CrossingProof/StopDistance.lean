import CrossingProof.FaceStops

/- Chapter 8. §8.3. Distances to the next mark or least corner decrease by one. The positions traversed before that stop are distinct. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Euler.Runs

open Function
variable {D : Type} {M b : ℕ} (r : Runs D M b)

lemma shorter (d) (h : ¬ r.stop d) : r.dist d = r.dist (r.perm d) + 1 := by
  apply le_antisymm
  · exact Nat.find_min' (r.hit d) (m:=r.dist (r.perm d)+1) (r.ends (r.perm d))
  have a : r.stop (r.perm^[r.dist d] d) := r.ends d
  cases e : r.dist d with
  | zero => rw [e,iterate_zero_apply] at a; exact (h a).elim
  | succ i =>
    rw [e,iterate_succ_apply] at a
    exact Nat.succ_le_succ (Nat.find_min' (r.hit _) a)

lemma root_next (d) (h : r.mark d = none) : r.root (r.perm d) = r.root d := by
  by_cases e : r.stop d
  · rw [r.fixed d e]
    have m := e.resolve_left (not_not.mpr h)
    have v := r.onward (show r.perm d ∈ r.orbit d from ⟨1,rfl⟩) (r.mem (r.perm d))
    have t := (r.ends (r.perm d)).resolve_left (not_not.mpr (m _ v).1)
    exact r.inj (le_antisymm (t _ (r.rev v)).2 (m _ v).2)
  rw [root,root,r.shorter d e,iterate_succ_apply]

lemma minimal (d) : r.key (r.root d) ≤ r.key d := by
  rcases r.ends d with a|a
  · by_cases h : r.mark d = none
    · exact r.priority _ _ a h
    rw [r.root_stop d h]
  exact (a d (r.rev (r.mem d))).2

lemma bounded (d) : r.dist d < M := by
  have aux (i : ℕ) (hi : i ≤ r.dist d) : r.dist (r.perm^[i] d) + i = r.dist d := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e := ih (by omega)
      have ne : ¬ r.stop (r.perm^[i] d) := fun h => by have := r.zero _ h; omega
      rw [iterate_succ_apply']
      have := r.shorter _ ne
      omega
  let f (i : Fin (r.dist d+1)) := r.perm^[i.val] d
  have inj : Injective f := by
    intro i j h
    have a := aux i (by omega)
    have b := aux j (by omega)
    unfold f at h
    rw [h] at a
    exact Fin.ext (by omega)
  simpa only [Nat.card_fin,Nat.lt_iff_add_one_le] using Nat.card_le_card_of_injective _ (r.inj.comp inj)

lemma invariant {A : Type} (f : D → A) (h : ∀ d, r.mark d = none → f (r.perm d) = f d)
    (d : D) : f (r.root d) = f d := by
  induction d using (measure r.dist).wf.induction with
  | h d ih =>
    by_cases e : r.stop d
    · rw [r.fixed _ e]
    have m : r.mark d = none := by_contra fun z => e (.inl z)
    rw [← r.root_next d m,ih (r.perm d) (show r.dist (r.perm d) < r.dist d by
      rw [r.shorter d e]; omega),h d m]

end SumProductProof.Map.Euler.Runs

end

