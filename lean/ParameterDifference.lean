import Mathlib

/- Formal finite differences. A polynomial translation fixing the parameter and
reducing to identity modulo it has leading iterate given by the tangent. -/
set_option autoImplicit false
set_option maxHeartbeats 510000
namespace ParameterDifference
noncomputable section
open Polynomial fwdDiff
variable {R : Type} [CommRing R] {p : ℕ}
variable {E : Polynomial R →+* Polynomial R} {D : R → R}

structure Lift (E : Polynomial R →+* Polynomial R) (D : R → R) : Prop where
  fix : E X = X
  nil : ∀ a, (E (C a)).coeff 0 = a
  lin : ∀ a, (E (C a)).coeff 1 = D a

def diff (E : Polynomial R →+* Polynomial R) (P : Polynomial R) := E P - P

lemma const_part (P : R[X]) : ∃ Q : R[X], P = C (P.coeff 0) + X * Q := by
  obtain ⟨Q,hQ⟩ := (X_dvd_iff.mpr (show (P - C (P.coeff 0)).coeff 0 = 0 by simp))
  exact ⟨Q,by rw [← hQ]; abel⟩

lemma Lift.fixed (h : Lift E D) (P : R[X]) : (E P).coeff 0 = P.coeff 0 := by
  obtain ⟨Q,hQ⟩ := const_part P
  conv_lhs => rw [hQ,map_add,map_mul,h.fix,coeff_add,h.nil,coeff_X_mul_zero,add_zero]

lemma Lift.next (h : Lift E D) (P : R[X]) :
    ∃ Q, diff E P = X * Q ∧ Q.coeff 0 = D (P.coeff 0) := by
  obtain ⟨Q,hQ⟩ := X_dvd_iff.mpr (show (diff E P).coeff 0 = 0 by simp [diff,h.fixed])
  refine ⟨Q,hQ,?_⟩
  rw [← coeff_X_mul,← hQ]
  obtain ⟨F,hF⟩ := const_part P
  conv_lhs => rw [hF,diff,map_add E,map_mul E,h.fix,coeff_sub,coeff_add,coeff_add,coeff_X_mul,coeff_X_mul]
  simp [h.lin,h.fixed]

lemma Lift.leading (h : Lift E D) (a : R) (n : ℕ) :
    ∃ Q, (diff E)^[n] (C a) = X^n * Q ∧ Q.coeff 0 = D^[n] a := by
  induction n with
  | zero => exact ⟨C a,by simp⟩
  | succ n ih =>
    obtain ⟨P,hP,h0⟩ := ih
    obtain ⟨Q,hQ,h1⟩ := h.next P
    refine ⟨Q,?_,by rw [h1,h0,Function.iterate_succ_apply']⟩
    rw [Function.iterate_succ_apply',hP,diff,map_mul,map_pow,h.fix,← mul_sub,pow_succ,mul_assoc]
    exact congrArg (X^n * ·) hQ

lemma diff_orbit (E : R[X] →+* R[X]) (P : R[X]) (k m : ℕ) :
    (fwdDiff (1:ℕ))^[k] (fun n => E^[n] P) m = E^[m] ((diff E)^[k] P) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',fwdDiff,ih,ih,Function.iterate_succ_apply E m,
      Function.iterate_succ_apply' (diff E)]
    have e (a b : R[X]) : E^[m] (a-b) = E^[m] a - E^[m] b := by
      induction m with
      | zero => rfl
      | succ n hn => simp only [Function.iterate_succ_apply',hn,map_sub]
    exact (e _ _).symm

lemma diff_prime [Fact p.Prime] [CharP R p] (E : R[X] →+* R[X]) (P : R[X]) :
    E^[p] P = P + (diff E)^[p] P := by
  have hp : Nat.Prime p := Fact.out
  have eq := shift_eq_sum_fwdDiff_iter (1:ℕ) (fun n => E^[n] P) p 0
  simp only [diff_orbit,smul_eq_mul,mul_one,zero_add,Function.iterate_zero_apply] at eq
  rw [eq,Finset.sum_range_succ,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hp.pos)]
  · simp
  intro i hi hne
  rw [nsmul_eq_mul,(CharP.cast_eq_zero_iff R[X] p _).mpr
    (hp.dvd_choose_self hne (Finset.mem_range.mp hi)),zero_mul]

lemma Lift.advance [Fact p.Prime] [CharP R p] {F : R[X] →+* R[X]} {L : R → R}
    (h : Lift E D) (k : Lift F L) (he : ∀ a, E^[p] (C a) = expand R p (F (C a))) : D^[p] = L := by
  funext a
  have hp := (Fact.out : Nat.Prime p).pos
  obtain ⟨Q,hQ,h0⟩ := h.leading a p
  have h1 := coeff_expand_mul hp (F (C a)) 1
  rw [one_mul,← he,diff_prime,hQ,coeff_add,coeff_X_pow_mul',ite_eq_left le_rfl,
    Nat.sub_self,h0,k.lin,coeff_C,ite_eq_right hp.ne',zero_add] at h1
  exact h1
end
end ParameterDifference
