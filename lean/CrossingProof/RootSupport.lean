import CrossingProof.LocalSoundness
import CrossingProof.KeySupports

/- Chapter 8. §8.6. Counting the two contributions from each marked row bounds their support by 2N, even after grouping. -/
set_option autoImplicit false
set_option maxHeartbeats 1660000
noncomputable section
open Classical
namespace SumProductProof.First.Annotation

variable {s : Scale} {B : Library s} {x : s.Input} {M R K : ℕ}
  (P : Annotation B M R K) 

def rootLoad (m : Multiset P.Row) :=
  supportSize ((m.map (B.markCharge ∘ P.plain)).sum)

lemma root_size (m : Multiset B.Row) :
    (m.map (fun r => supportSize (B.markCharge r))).sum ≤ (B.marked m).card * 2 := by
  induction m using Multiset.induction_on with
  | empty => simp [Library.marked,Library.roots]
  | cons v m ih =>
    rw [Multiset.map_cons,Multiset.sum_cons]
    unfold Library.marked Library.roots at ih ⊢
    by_cases h : B.first v.2
    · simp [Library.markCharge,h,add_mul,add_comm] at ih ⊢
      have a : supportSize (ticket (B.identity v)) ≤ 2 := supportSize_pair _ _
      omega
    simpa [Library.markCharge,h] using ih

lemma root_budget (m : Multiset P.Row) (h : P.Sound x m) :
    (∑ k : Fin M, P.rootLoad (P.soup.group m k)) ≤ s.N * 2 := by
  have e := root_size (P.erase m)
  rw [h.2.marks,Library.markAll,Multiset.card_tab,Nat.card_eq_fintype_card,s.pid_card,erase,
    Multiset.map_map] at e
  exact (split_support m P.key (B.markCharge ∘ P.plain)).trans e

def outgoing (m : Multiset P.Row) :=
  supportSize ((m.map (portCharge P.wire)).sum)

lemma row_support (m : Multiset P.Row) : supportSize (P.soup.charges m) ≤
    P.rootLoad m + (Nat.card B.D + P.outgoing m) := by
  rw [supportSize_case,supportSize_case]
  simp_rw [P.sum_input,P.sum_delta,P.sum_port,← B.sum_marks,erase,Multiset.map_map]
  exact Nat.add_le_add le_rfl (Nat.add_le_add (supportSize_le _) le_rfl)

end SumProductProof.First.Annotation

end

