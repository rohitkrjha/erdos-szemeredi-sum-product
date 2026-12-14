import CrossingProof.StopDistance

/- Chapter 8. §8.3. Along every cut-face segment, the mark at its end is constant. Summing these indicators around the permutation forces equal multiplicities of consecutive labels. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Euler.Runs

open Function
variable {D : Type} {M b : ℕ} (r : Runs D M b)

variable [NeZero b]
def Ordered := ∀ d i, r.mark d = some i → r.mark (r.root (r.perm d)) = some (i+1)

lemma Ordered.count {r : Runs D M b} (ord : r.Ordered) [Fintype D] (j : Fin b) :
    (Finset.univ.filter fun d => r.mark d = some (j+1)).card =
      (Finset.univ.filter fun d => r.mark d = some j).card := by
  let w (i : Fin b) d : ℕ := if r.mark d = some i then 1 else 0
  let a d := w (j+1) (r.root d)
  have transition (d) : w (j+1) d + a (r.perm d) = w j d + a d := by
    cases e : r.mark d with
    | none => simp [w,a,e,r.root_next _ e]
    | some k =>
      have here := r.root_stop d (by simp [e])
      simp [a,w,e,here,ord d k e,add_comm]
  have h : (∑ d, w (j+1) d) + ∑ d, a d = (∑ d, w j d) + ∑ d, a d := by
    conv_lhs => rhs; rw [← Equiv.sum_comp r.perm a]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => transition d
  simpa [w] using Nat.add_right_cancel h

lemma Ordered.each {r : Runs D M b} (ord : r.Ordered) (h : ∃! d, r.mark d = some 0) (i : Fin b) :
    ∃! d, r.mark d = some i := by
  have := r.finite
  let _ := Fintype.ofFinite D
  have one (j : Fin b) : (Finset.univ.filter fun d => r.mark d = some j).card = 1 ↔
      ∃! d, r.mark d = some j := by
    rw [Finset.card_eq_one]
    constructor
    · rintro ⟨x,hx⟩
      have atx (y) : r.mark y = some j ↔ y = x := by
        simpa using (Finset.ext_iff.mp hx y)
      exact ⟨x,(atx _).mpr rfl,fun y => (atx y).mp⟩
    rintro ⟨x,hx,u⟩
    refine ⟨x,Finset.ext fun y => ?_⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨u y, by rintro rfl; exact hx⟩
  refine (one i).mp (cycle_induction (P:=fun j =>
    (Finset.univ.filter fun d => r.mark d = some j).card = 1)
    ((one 0).mpr h) (fun j g => (ord.count j).trans g) i)

end SumProductProof.Map.Euler.Runs

end

