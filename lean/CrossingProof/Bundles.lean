import CrossingProof.Strands

/- Chapter 8. §8.2. Verify the constraint and cost identities for adding or removing one pack of parallel bits. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch.Web

open Crossing
variable {X Y : Space} {N w s : ℕ} {e : Edge N}
variable (W : Web N X)

def put (t : Strand X e) : Web N X := ⟨Function.update W.strand e t⟩
@[simp] lemma here (t : Strand X e) : (W.put t).strand e = t := Function.update_self e t W.strand
lemma elsewhere (t : Strand X e) (p) (h : p ≠ e) : (W.put t).strand p = W.strand p :=
  Function.update_of_ne h ..

lemma changed {V : Web N X} (h : ∀ p, p ≠ e → V.strand p = W.strand p)
    {k : ℕ} (hd : V.d e = W.d e + k) {P : X.el → Prop}
    (a : ∀ x, (V.strand e).Ok x ↔ (W.strand e).Ok x ∧ P x) :
    (∀ x, V.Ok x ↔ W.Ok x ∧ P x) ∧ (∀ f, V.cost f = W.cost f + k*f e) := by
  have c (x : X.el) (p : Edge N) :
      (V.strand p).Ok x ↔ (W.strand p).Ok x ∧ (p=e → P x) := by
    by_cases z : p = e
    · subst p;simpa using a x
    simp [z,h p z]
  have g (p) : V.d p = W.d p + if p=e then k else 0 := by
    by_cases z : p = e
    · subst p;simpa using hd
    simp [d,h p z,z]
  constructor
  · intro x
    simp only [Ok,c,forall_and,forall_eq]
  intro f
  simp [cost,g,add_mul,Finset.sum_add_distrib]

lemma add (t : Strand X e) :
    ∃ V : Web N X, (∀ x, V.Ok x ↔ W.Ok x ∧ t.Ok x) ∧
      (∀ f, V.cost f = W.cost f + t.d*f e) := by
  let u := (W.strand e).merge t
  refine ⟨W.put u,W.changed (W.elsewhere u) ?_ ?_⟩
  · rw [d,here]
    rfl
  intro x
  rw [here]
  exact Strand.merge_ok ..

lemma split {k : ℕ} (h : k ≤ W.d e) :
    ∃ (a b : X.el → Label k) (V : Web N X),
      Local e.src a ∧ Local e.tgt b ∧ (∀ p, p ≠ e → V.d p = W.d p) ∧
      (∀ x, W.Ok x ↔ V.Ok x ∧ a x = b x) ∧ (∀ f, W.cost f = V.cost f + k*f e) := by
  obtain ⟨a,b,t,x,y,v,r⟩ := (W.strand e).peel h
  have u : W.d e = (W.put t).d e + k := by unfold d;rw [here];exact v
  have z (s) : (W.strand e).Ok s ↔ ((W.put t).strand e).Ok s ∧ a s = b s := by
    rw [here,r]
  exact ⟨a,b,W.put t,x,y,fun p hp => congrArg Strand.d (W.elsewhere t p hp),
    (W.put t).changed (fun p hp => (W.elsewhere t p hp).symm) u z⟩

end SumProductProof.Patch.Web

end

