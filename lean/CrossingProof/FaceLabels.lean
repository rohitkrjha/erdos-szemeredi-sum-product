import CrossingProof.StopDistance

/- Chapter 8. §8.3. Local tests force the stop name, distance, and terminal number simultaneously. The identity of the next marked port can be read even along a long face. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Euler.Runs

open Function
variable {D : Type} {M b : ℕ} (r : Runs D M b)

abbrev Label (M b : ℕ) := Fin M × Fin M × Option (Fin b)

def label (d : D) : Label M b := (r.key (r.root d),⟨r.dist d,r.bounded d⟩,r.mark (r.root d))

structure Check (key : Fin M) (mark : Option (Fin b)) (l e : Label M b) : Prop where
  bound : l.1 ≤ key
  done : l.1 = key → l.2.1.val = 0 ∧ l.2.2 = mark
  step : l.1 ≠ key → mark = none ∧ l.2.1.val = e.2.1.val + 1
  keep : mark = none → l.1 = e.1 ∧ l.2.2 = e.2.2

def Pass (u : D → Label M b) :=
  ∀ d, Check (r.key d) (r.mark d) (u d) (u (r.perm d))

lemma at_root (d) : (r.label d).1 = r.key d ↔ r.root d = d := r.inj.eq_iff
lemma rooted (d) : (r.label (r.root d)).1 = r.key (r.root d) := (r.at_root _).mpr (r.root_root d)

lemma valid : r.Pass r.label := by
  intro d
  refine ⟨r.minimal _,?_,?_,?_⟩
  · intro a
    have eq := (r.at_root d).mp a
    have q := r.ends d
    rw [eq] at q
    exact ⟨r.zero _ q,congrArg r.mark eq⟩
  · intro a
    have h : ¬ r.stop d := fun q => a ((r.at_root d).mpr (r.fixed d q))
    exact ⟨by_contra fun e => h (.inl e),r.shorter d h⟩
  · intro e
    simp [label,r.root_next d e]

lemma force (u : D → Label M b) (h : r.Pass u) (d : D) : (u d).1 = r.key (r.root d) := by
  apply le_antisymm
  · have e := r.invariant (fun x => (u x).1) (fun x m => ((h x).keep m).1.symm) d
    exact e.symm.le.trans (h _).bound
  induction d using (measure (fun x => (u x).2.1.val)).wf.induction with
  | h d ih =>
    by_cases e : (u d).1 = r.key d
    · rw [e]; exact r.minimal d
    obtain ⟨m,k⟩ := (h d).step e
    rw [((h d).keep m).1,← r.root_next d m]
    exact ih (r.perm d) (show (u (r.perm d)).2.1.val < (u d).2.1.val by omega)

lemma unique (u : D → Label M b) (h : r.Pass u) : u = r.label := by
  funext d
  have eq (a) : (u a).1 = (r.label a).1 := r.force u h a
  induction d using (measure (fun x => (u x).2.1.val)).wf.induction with
  | h d ih =>
    refine Prod.ext (eq _) (Prod.ext (Fin.ext ?_) ?_)
    · by_cases e : (u d).1 = r.key d
      · exact ((h d).done e).1.trans ((r.valid d).done ((eq _).symm.trans e)).1.symm
      have k := ((h d).step e).2
      have t := ((r.valid d).step (by rwa [← eq])).2
      rw [k,t,ih _ (show (u (r.perm d)).2.1.val < (u d).2.1.val by omega)]
    · have m := r.invariant (fun x => (u x).2.2) (fun x e => ((h x).keep e).2.symm) d
      exact m.symm.trans ((h _).done ((eq _).trans (r.rooted d))).2

end SumProductProof.Map.Euler.Runs

end

