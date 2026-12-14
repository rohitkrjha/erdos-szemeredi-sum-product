import CrossingProof.TerminalCount
import CrossingProof.EdgeRank
import CrossingProof.EulerEquality

/- Chapter 8. §8.3. One coordinate per cut-face stop. An indicator of a single stop detects any incorrect terminal successor. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Euler.Net

open Function Module
variable {V : Type} {b : ℕ} (N : Net V b)

variable {M : ℕ} (r : Runs (Dart V) M b)
    (p : r.perm = face N.g)
    (marks : ∀ d i, r.mark d = some i ↔ d = N.t i)
include marks

lemma marked (d : Dart V) : d ∈ N.boundary ↔ r.mark d ≠ none := by
  rw [Option.ne_none_iff_exists',boundary,List.mem_ofFn]
  exact exists_congr fun i => eq_comm.trans (marks d i).symm

include p

lemma constant_on (x : Dart V → ℚ) :
    x ∈ N.faces ↔ ∀ d, x (r.root d) = x d := by
  constructor
  · intro h
    apply r.invariant
    intro d hd
    rw [p]
    exact h d (by simp [N.marked r marks,hd])
  intro eq d hd
  have hm : r.mark d = none := by simpa [N.marked r marks] using hd
  rw [← p,← eq (r.perm d),r.root_next d hm,eq]

lemma face_rank [Fintype V] : finrank ℚ N.faces = Nat.card {d // r.root d = d} := by
  apply rank_of_samples
  constructor
  · intro x y e
    refine Subtype.ext (funext fun d => ?_)
    rw [← (N.constant_on r p marks _).mp x.property d,
      ← (N.constant_on r p marks _).mp y.property d]
    exact congrFun e ⟨_,r.root_root d⟩
  intro f
  let x d := f ⟨r.root d,r.root_root d⟩
  have hx : x ∈ N.faces := (N.constant_on r p marks _).mpr fun d =>
    congrArg f (Subtype.ext (r.root_root d))
  exact ⟨⟨x,hx⟩,funext fun u => congrArg f (Subtype.ext u.property)⟩

variable [NeZero b]

lemma order_iff : (∀ c : N.faces, N.Follows c.val) ↔ r.Ordered := by
  constructor
  · intro h d i hd
    have e := (marks d i).mp hd
    subst d
    apply (marks _ _).mpr
    let z := N.t (i+1)
    let x (d : Dart V) : ℚ := if r.root d = z then 1 else 0
    have hx : x ∈ N.faces := (N.constant_on r p marks _).mpr (by simp [x,r.root_root])
    have e : x (r.perm (N.t i)) = x z := by rw [p]; exact h ⟨x,hx⟩ i
    have f : r.root z = z := r.root_stop _ ((N.marked r marks _).mp (N.mem _))
    simpa [x,f] using e
  intro h c i
  have e := (marks _ _).mp (h _ i ((marks _ i).mpr rfl))
  rw [← p,← e,(N.constant_on r p marks _).mp c.property]

lemma criterion_local [Fintype V] :
    N.g.Disk N.boundary ↔
      (Nat.card {d // r.root d = d} + Nat.card V =
        Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (N.g.flip d)} + 1) ∧ r.Ordered := by
  rw [N.criterion,N.face_rank r p marks,N.order_iff r p marks]
  rw [N.edge_rank r.key r.inj (fun d => r.mark d ≠ none ∨ r.key d < r.key (N.g.flip d))
    (by simp [N.marked r marks])]

end SumProductProof.Map.Euler.Net

end

