import CrossingProof.AddressTotals

/- Chapter 8. §8.5. A false input bit can receive no requests. A true bit pays for all its possible requests, even if every processor asks for it. Thus the additive test is precisely a read-only memory consistency test. -/
set_option autoImplicit false
set_option maxHeartbeats 1560000
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable {s : Scale} [s.Ample]

variable (x : s.Input) (i : s.Pin) (v : Plans s)

lemma permitted_iff :
    Permitted x i v ↔ ∀ q, balance x i v (.inr (.inr q)) ≤ 0 := by
  constructor
  · intro h q
    rw [balance_pid]
    by_cases e : x q = true
    · rw [ite_eq_left e]
      have := hits_bound x i v q
      omega
    rw [ite_eq_right e]
    have z : hits x i v q = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨p,a,j⟩ g
      apply e
      rw [(Finset.mem_filter.mp g).2]
      exact h p a j
    rw [z]
    simp
  · intro h p a j
    let r : Reqs s := (p,a,j)
    let q := req x i v r
    change x q = true
    by_contra e
    have one := Finset.card_pos.mpr
      (show (hits x i v q).Nonempty from ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩)
    have b := h q
    rw [balance_pid,ite_eq_right e] at b
    omega

lemma admissible_iff :
    Admissible x i v ↔ Monotone (queue v) ∧ Fits (cargo x i v) := by
  change _ ↔ _ ∧ ∀ d, balance x i v d ≤ limit d
  constructor
  · intro a
    refine ⟨a.sorted,?_⟩
    rintro (b|j|p)
    · rw [balance_box]
      exact a.box b
    · rw [balance_special]
      exact a.special j
    · exact (permitted_iff x i v).mp a.permitted p
  · rintro ⟨u,g⟩
    refine ⟨(permitted_iff x i v).mpr (fun p => g (.inr (.inr p))),u,fun b => ?_,fun j => ?_⟩
    · rw [← balance_box]
      exact g (.inl b)
    · rw [← balance_special]
      exact g (.inr (.inl j))

end SumProductProof.Host

end

