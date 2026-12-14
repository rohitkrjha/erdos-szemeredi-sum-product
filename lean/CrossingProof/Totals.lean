import CrossingProof.Children

/- Chapter 8. §8.3. Subtree totals are forced. Summing all the local recurrences counts every nonroot exactly once on the right. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator.Parent

variable {V : Type} {M : ℕ} {G : Map V} {root : V → Bool} {p : V → Label M}

def subpay (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port) :=
  if child G p v i then s (G.flip (v,i)).1 else 0

def Totals (G : Map V) (p : V → Label M) (w s : V → ℕ) :=
  ∀ v, s v = w v + ∑ i, subpay G p s v i

variable {s w : V → ℕ}

lemma totals (h : Valid G root p) (w : V → ℕ) : ∃! s, Totals G p w s := by
  apply triangular (measure (fun v => M-depth (p v))).wf
    (fun f v => w v + ∑ i, subpay G p f v i)
  intro v a b dep
  apply congrArg (w v + ·)
  apply Finset.sum_congr rfl
  intro i _
  unfold subpay
  split
  next e =>
    have g := h.child_lt v i e
    have l : depth (p (G.flip (v,i)).1) < M := (p _).1.isLt
    apply dep
    change M-depth _ < M-depth _
    omega
  rfl

lemma Totals.root_val [Fintype V] (t : Totals G p w s) (h : Valid G root p)
    (u : ∃! x, root x = true) (r : V) (er : root r = true) : s r = ∑ v, w v := by
  have sum : ∑ v, ∑ i, subpay G p s v i = ∑ v, if v = r then 0 else s v := calc
    _ = ∑ d : Dart V, subpay G p s d.1 d.2 := (Fintype.sum_prod_type ..).symm
    _ = ∑ d : Dart V, if sends (p d.1) d.2 then s d.1 else 0 :=
      Fintype.sum_equiv G.involutive.toPerm _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro v _
      by_cases e : v = r
      · simp [sends,e,(h.root_iff r).mp er]
      have d : depth (p v) ≠ 0 := fun a => e (u.unique ((h.root_iff v).mpr a) er)
      simp [sends,d,e]
  have a : ∑ v, s v = _ := Finset.sum_congr rfl fun v _ => t v
  rw [Finset.sum_add_distrib,sum] at a
  have b : (∑ v, s v) = s r + ∑ v, if v = r then 0 else s v := by
    conv_rhs => lhs;rw [show s r = ∑ v, if v = r then s v else 0 by simp]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by split <;> simp
  exact Nat.add_right_cancel (b.symm.trans a)

lemma Totals.child_le (h : Totals G p w s) (v) (i) (c : child G p v i) :
    s (G.flip (v,i)).1 ≤ s v := by
  have g : subpay G p s v i ≤ ∑ j, subpay G p s v j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [subpay,ite_eq_left c] at g
  rw [h v]
  exact g.trans (Nat.le_add_left ..)

lemma Totals.bound [Fintype V] (t : Totals G p w s) (h : Valid G root p)
    (u : ∃! x, root x = true) (v) : s v ≤ ∑ z, w z :=
  h.topDown (P:=fun x => s x ≤ ∑ z, w z)
    (fun _ e => (t.root_val h u _ e).le) (fun _ _ c b => (t.child_le _ _ c).trans b) v

end SumProductProof.Separator.Parent

end

