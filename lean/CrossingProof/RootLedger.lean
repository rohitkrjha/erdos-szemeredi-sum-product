import CrossingProof.StampedFibers

/- Chapter 8. §8.6. The roots carry exactly one header per processor. Their sum implements the common correction once at the all-zero address. -/
set_option autoImplicit false
set_option maxHeartbeats 1490000
noncomputable section
open Classical
namespace SumProductProof.First.Library

variable {s : Scale} (B : Library s) {x : s.Input}

lemma count_first (m : Multiset B.L.R) : (m.filter B.first).card = B.L.roots m := by
  rw [Knit.roots,Multiset.count_map]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ => eq_comm)

lemma root_values {A : Type} (t : B.Job x) (f : s.Header → A) :
    (B.roots (B.rows t)).map (fun r => f r.1) = Multiset.tab (fun p => f (head x t.1 p)) := by
  rw [roots,rows,select_pile,map_pile,Multiset.tab_eq_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Multiset.filter_map,Multiset.map_map]
  change (((t.2 p).rows.filter B.first).map (fun _ => f (head x t.1 p))) = _
  simp [B.count_first,(t.2 p).valid.roots]

lemma mark_rows (t : B.Job x) : B.marked (B.rows t) = markAll x :=
  B.root_values t (fun h => (h.1,h.2.1))

lemma sum_pick {A C : Type} [AddCommMonoid C] (m : Multiset A) (P : A → Prop) [DecidablePred P]
    (f : A → C) :
    (m.map (fun r => if P r then f r else 0)).sum = ((m.filter P).map f).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => by_cases h : P a <;> simp [h,ih]

lemma origin {A : Type} [AddCommMonoid A] (t : B.Job x) (f : s.Pin → A) :
    ((B.rows t).map (fun r => if B.anchor r then f r.1.2.2 else 0)).sum = f t.1.1 := by
  let g (u : s.Header) := if u.1 = s.zeroID then f u.2.2 else 0
  have eq : (fun r => if B.anchor r then f r.1.2.2 else 0) =
      (fun r => if B.first r.2 then g r.1 else 0) := by
    funext r
    by_cases h : B.first r.2 <;> simp [anchor,h,g]
  rw [eq,sum_pick]
  change ((B.roots (B.rows t)).map (fun r => g r.1)).sum = _
  rw [B.root_values,Multiset.sum_tab]
  simp [g,head]

end SumProductProof.First.Library

end

