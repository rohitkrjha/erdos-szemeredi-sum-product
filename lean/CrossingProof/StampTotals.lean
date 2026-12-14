import CrossingProof.RootLedger

/- Chapter 8. §8.6. Summing the stamped data recovers exactly the panel gate, exponent and signed product. No pin contribution is multiplied by the number of processors. -/
set_option autoImplicit false
set_option maxHeartbeats 1490000
noncomputable section
open Classical
namespace SumProductProof.First.Library

variable {s : Scale} (B : Library s) {x : s.Input}

lemma add_price (t : B.Job x) :
    ((B.rows t).map (fun r => B.L.charge r.2)).sum = B.price t := by
  rw [rows,map_pile,Multiset.sum_sum]
  simp only [Multiset.map_map]
  rfl

lemma add_power (t : B.Job x) : B.exponent (B.rows t) = B.packed t := by
  unfold exponent power
  rw [Multiset.sum_map_add,B.origin t (fun i => -(i.val : ℤ)),add_comm,packed,
    CostGate.exponent,← B.add_price,Pi.multiset_sum_apply,Multiset.map_map]
  rfl

lemma aggr (t : B.Job x) :
    B.aggregate (B.rows t) = B.price t + B.adjust t.1.1 := by
  unfold aggregate delta
  rw [Multiset.sum_map_add,B.add_price,B.origin]

lemma gate (t : B.Job x) :
    (∀ d, B.aggregate (B.rows t) d ≤ 0) ↔ B.accepted t := by
  rw [B.aggr]
  apply forall_congr'
  intro d
  change B.price t d + (B.C.slope d * s.power t.1 - B.C.limit d) ≤ 0 ↔ _
  rw [← add_sub_assoc,sub_nonpos]

lemma check_rows (h : B.Feasible) (t : B.Job x) :
    B.Checks x (B.rows t) ↔ B.accepted t := by
  refine ⟨fun c => (B.gate t).mp c.gate,fun a => ?_⟩
  obtain ⟨le,lo,hi⟩ := h _ _ a
  rw [← B.add_power] at lo hi
  exact ⟨B.mark_rows t,(B.gate _).mpr a,by simpa [rows,Multiset.card_sum] using le,lo,hi⟩

lemma job_product (t : B.Job x) : B.term (B.rows t) =
    (2:ℝ)^B.packed t * ((∏ p, B.L.weight (t.2 p).rows : ℤ) : ℝ) := by
  rw [term,B.add_power,rows,map_pile,Multiset.prod_sum]
  simp only [Multiset.map_map]
  rfl

end SumProductProof.First.Library

end

