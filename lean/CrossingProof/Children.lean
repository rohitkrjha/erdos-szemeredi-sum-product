import CrossingProof.ShortestPath

/- Chapter 8. §8.3. Every nonroot sends exactly once. Children are strictly deeper, so both parent-first and child-first recursions are well founded. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator.Parent

variable {V : Type} {M : ℕ} {G : Map V} {root : V → Bool} {p : V → Label M}

abbrev sends (a : Label M) (i : Port) := depth a ≠ 0 ∧ i = a.2
def child (G : Map V) (p : V → Label M) (x : V) (i : Port) :=
  sends (p (G.flip (x,i)).1) (G.flip (x,i)).2

instance {x : V} {i : Port} : Decidable (child G p x i) := by unfold child;infer_instance

lemma child_flip (G : Map V) (p : V → Label M) (d : Dart V) :
    child G p (G.flip d).1 (G.flip d).2 ↔ sends (p d.1) d.2 := by simp [child]

lemma Valid.send_lt (h : Valid G root p) (d : Dart V) (e : sends (p d.1) d.2) :
    depth (p (G.flip d).1) < depth (p d.1) := by
  obtain ⟨v,i⟩ := d
  change sends (p v) i at e
  obtain ⟨a,rfl : i = _⟩ := e
  have f := Bool.eq_false_iff.mpr (mt (h.root_iff v).mp a)
  exact Nat.lt_of_succ_le (((h v).2.2 f).1.symm.le)

lemma Valid.child_lt (h : Valid G root p) (v : V) (i : Port) (e : child G p v i) :
    depth (p v) < depth (p (G.flip (v,i)).1) := by simpa using h.send_lt (G.flip (v,i)) e

lemma Valid.topDown (h : Valid G root p) {P : V → Prop}
    (base : ∀ v, root v = true → P v)
    (step : ∀ v i, child G p v i → P v → P (G.flip (v,i)).1) (v) : P v := by
  induction v using (measure (fun x => depth (p x))).wf.induction with
  | h v ih =>
    by_cases r : root v = true
    · exact base v r
    let d := (v,(p v).2)
    have a : sends (p d.1) d.2 := ⟨mt (h.root_iff v).mpr r,rfl⟩
    have g := step _ _ ((child_flip G p d).mpr a) (ih _ (h.send_lt d a))
    simpa [d] using g

end SumProductProof.Separator.Parent

end

