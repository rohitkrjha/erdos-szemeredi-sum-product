import JetBounds

/- A low degree representative of the inverse in a weighted jet ring. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
namespace LocalInverse
noncomputable section
open Classical Finset MvPolynomial SignedWeights WittTools WittGrading PivotEnergy
open WittEvaluation JetBounds
open Finsupp (weight)
open SlotCounts (Slot Expn)
variable {α K : Type} [Field K] {p s N : ℕ} [Fact p.Prime]
variable {z : Points α p s K} {f g : Scalar α s K} {d : ℤ}

lemma positive (h : run (RingHom.id K) z f = 0) : High z 1 f := by
  apply high_iff.mpr
  intro x hx
  have he : x ≠ 0 := by
    intro he
    rw [he,mem_support_iff,shift_null,h] at hx
    exact hx rfl
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr he
  have hp := (Fact.out : Nat.Prime p).pos
  have hh := Finsupp.le_weight_of_ne_zero' (SlotCounts.wt p) (Finsupp.mem_support_iff.mp hi)
  rw [w_deg]
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero i.2.val hp.ne')).trans hh

lemma undo (z : Points α p s K) (f : Scalar α s K) : shift z (shift (-z) f) = f := by
  change run C (fun i => vars p (s+1) K i + change p (s+1) C (z i)) (shift (-z) f) = f
  rw [shift_run]
  simp only [Pi.neg_apply,map_neg,add_neg_cancel_right,run_vars]

variable [CharP K p] [Infinite K]

lemma shift_bound (z : Points α p s K) (h : Bound (deg p) d f) :
    Bound (deg p) d (shift z f) := by
  refine substitute h (g := fun i => vars p (s+1) K i + change p (s+1) C (z i)) ?_
  intro i
  apply Gr.add (Gr.indet (u := fun _ => 1) i) _ le_rfl
  intro j
  rw [change_apply]
  exact (Bound.const _ _).mono (by positivity)

lemma representative (N : ℕ) (z : Points α p s K) (f : Scalar α s K) :
    ∃ g, Bound (deg p) N g ∧ High z ((N:ℤ)+1) (f-g) := by
  let P := shift z f
  let B (x : Expn α s) := weight (deg p) x ≤ N
  let q := fun x => monomial x (P.coeff x)
  let A := ∑ x ∈ P.support with B x, q x
  have ha : Bound (deg p) N A := Bound.sum fun x hx => (atom _ _ _).mono (mem_filter.mp hx).2
  refine ⟨shift (-z) A,shift_bound _ ha,?_⟩
  rw [High,map_sub,undo]
  have he : A + ∑ x ∈ P.support with ¬ B x, q x = P :=
    (sum_filter_add_sum_filter_not ..).trans (support_sum_monomial_coeff P)
  rw [sub_eq_iff_eq_add'.mpr he.symm]
  apply Bound.sum
  intro x hx
  have h : ¬ weight (deg p) x ≤ N := (mem_filter.mp hx).2
  exact (atom _ _ _).mono (by rw [low_eq]; omega)

theorem inverse (N : ℕ) (h : run (RingHom.id K) z f ≠ 0) :
    ∃ g, Bound (deg p) N g ∧ High z ((N:ℤ)+1) (g*f-1) := by
  let c := (run (RingHom.id K) z f)⁻¹
  let t := 1 - C c * f
  have ht : High z 1 t := by
    apply positive
    rw [show t = 1 - C c * f from rfl,map_sub,map_one,map_mul,run_C,RingHom.id_apply]
    exact sub_eq_zero.mpr (inv_mul_cancel₀ h).symm
  let g := (∑ i ∈ range (N+1), t^i) * C c
  have he : g*f-1 = -(t^(N+1)) := by
    have hh : C c*f = 1-t := (sub_sub_cancel ..).symm
    rw [show g = (∑ i ∈ range (N+1), t^i) * C c from rfl,
      mul_assoc,hh,geom_sum_mul_neg]
    abel
  have hg : High z ((N:ℤ)+1) (g*f-1) := by
    rw [he,High,map_neg]
    apply Bound.neg
    simpa only [High,Nat.cast_add,Nat.cast_one,mul_one] using ht.pow (N+1)
  obtain ⟨a,ha,hb⟩ := representative N z g
  refine ⟨a,ha,?_⟩
  rw [show a*f-1 = (g*f-1)-(g-a)*f by ring]
  exact hg.sub ((hb.mul (High.nonneg z f)).mono (by omega))

end
end LocalInverse
