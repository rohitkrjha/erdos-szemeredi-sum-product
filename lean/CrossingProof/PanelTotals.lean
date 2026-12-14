import CrossingProof.PanelTags
import CrossingProof.PanelCriteria

/- Chapter 8. §8.3. A forced tag assignment turns the global Euler condition into two sums of local contributions bounded by five. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Classical
namespace SumProductProof.PanelChecker

open Function SumProductProof.Map SumProductProof.Map.Euler
variable {M b : ℕ} {V : Type}
variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name)
local notation "R" => runs G t name hi

local notation "E" => view G t name
include hi
lemma verify [Fintype V] [NeZero b] (hr : ∃! v, t v = some 0) (hg : G.Preconn)
    (c : V → Tags M b) (hc : ∀ v, Generate (E c v)) :
    G.Panel t ↔ (∀ v, Verify (E c v)) ∧
      ∑ v, left (E c v) = ∑ v, right (E c v) + 1 := by
  obtain rfl := (generate_iff G t name hi _).mp hc
  let e := E (fun v p => (R).label (v,p))
  have stub : (∀ v, Verify (e v)) ↔
      (∀ v, t v ≠ none → G.flip (v,0) = (v,0)) ∧ (R).Ordered := by
    constructor
    · intro a
      exact ⟨fun v h => (R).inj ((a v).1 h),fun d => (a d.1).2 d.2⟩
    exact fun ⟨a,o⟩ v => ⟨fun h => congrArg (R).key (a v h), fun p => o (v,p)⟩
  have countEq : (∑ v, left (e v) = (∑ v, right (e v)) + 1) ↔ CountEq G R := by
    rw [CountEq,← sum_count,← sum_count]
    have a (v) : left (e v) = count (fun i => (R).root (v,i) = (v,i))+1 := by
      simp_rw [← (R).at_root]
      rfl
    simp only [a,Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
      Nat.card_eq_fintype_card]
    rfl
  rw [panel_iff G t name hi hr hg,stub,countEq]
  tauto

end SumProductProof.PanelChecker

end

