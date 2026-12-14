import CrossingProof.LocalChoice

/- Chapter 8. §8.3. A locally minimal distance gives a path of that length and bounds every competing path. The distance and parent port are forced. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator.Parent

variable {V : Type} {M : ℕ} {G : Map V} {root : V → Bool} {p : V → Label M}

lemma Valid.root_iff (h : Valid G root p) (v : V) : root v = true ↔ depth (p v) = 0 := by
  cases e : root v
  · have d : depth (p v) = depth (p (G.flip (v,(p v).2)).1)+1 := ((h v).2.2 e).1
    simp [d]
  simp [show depth (p v) = 0 from ((h v).2.1 e).1]

lemma Valid.path (h : Valid G root p) (x : V) : Path G root x (depth (p x)) := by
  induction x using (measure (fun v => depth (p v))).wf.induction with
  | h x ih =>
    cases e : root x
    · have d : depth (p x) = depth (p (G.flip (x,(p x).2)).1)+1 := ((h x).2.2 e).1
      rw [d]
      exact .step (G.adj_flip (x,(p x).2)) (ih _ (Nat.lt_of_succ_le d.symm.le))
    rw [(h.root_iff x).mp e]
    exact .nil x e

lemma Path.reached {v n} (h : Path G root v n) : ∃ y, root y = true ∧ G.Reach v y := by
  induction h with
  | nil x e => exact ⟨x,e,.refl _⟩
  | step a _ ih =>
    obtain ⟨y,e,k⟩ := ih
    exact ⟨y,e,a.reach.trans k⟩

lemma Valid.preconn (h : Valid G root p) (a : ∃! x, root x = true) : G.Preconn := by
  intro x y
  obtain ⟨v,e,k⟩ := (h.path x).reached
  obtain ⟨u,f,t⟩ := (h.path y).reached
  rw [a.unique f e] at t
  exact k.trans t.symm

lemma Valid.lower (h : Valid G root p) {x n} (a : Path G root x n) : depth (p x) ≤ n := by
  induction a with
  | nil x e => exact ((h.root_iff x).mp e).le
  | step adj _ ih =>
    obtain ⟨i,rfl⟩ := adj
    exact ((h _).1 i).trans (Nat.succ_le_succ ih)

lemma Valid.le (h : Valid G root p) {q : V → Label M} (u : Valid G root q) : p ≤ q := by
  have d (v) := h.lower (u.path v)
  have e (v) := le_antisymm (d v) (u.lower (h.path v))
  intro x
  refine ⟨d x,?_⟩
  cases f : root x
  · apply ((h x).2.2 f).2
    simp only [Map.env_self,Map.env_nbr,e]
    exact ((u x).2.2 f).1
  exact le_of_eq (((h x).2.1 f).2.trans ((u x).2.1 f).2.symm)

lemma Valid.unique (h : Valid G root p) {q : V → Label M} (u : Valid G root q) :
    p = q := le_antisymm (h.le u) (u.le h)

end SumProductProof.Separator.Parent

end

