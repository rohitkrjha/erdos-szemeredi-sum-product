import CopyingPenalty

/- The face selected by the weight is exactly the required pair of common indices. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Copy
noncomputable section
open Classical
open Real (log exp)

variable {S I J : Type} [Fintype I] {q : ℕ}

omit [Fintype I] in
lemma n_inj {x y : Fin q} (h : n x = n y) : x = y := by
  apply Fin.ext
  unfold n at h
  exact_mod_cast h

lemma exact_face {a : Cell I q} (o : I) (e : ∀ i, a.1 i = a.1 o) (f : rule o a = 0)
    (h : weight o a ≤ 0) :
    a.2.2 = a.1 o ∧ ∀ i, a.2.1 i = a.2.1 o := by
  rw [score o e f] at h
  have d : a.2.2 = a.1 o := by
    by_contra v
    have m : (n a.2.2 - n (a.1 o))^2 ≠ 0 :=
      pow_ne_zero _ (sub_ne_zero.mpr fun w => v (n_inj w))
    have b : 1 ≤ (n a.2.2 - n (a.1 o))^2 := by
      have := sq_nonneg (n a.2.2 - n (a.1 o))
      omega
    have l : 0 ≤ penalty I q := by unfold penalty; positivity
    linarith only [h,variance_lower o a.2.1,mul_le_mul_of_nonneg_left b l]
  unfold rule at f
  rw [d,sub_self,zero_sub,neg_eq_zero] at f
  rw [d,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,variance_eq o _ f] at h
  refine ⟨d,fun i => n_inj ?_⟩
  have m := Finset.single_le_sum (f:=fun i => (n (a.2.1 i) - n (a.2.1 o))^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith only [m.trans h]

lemma face_zero {a : Cell I q} (o : I) (e : ∀ i, a.1 i = a.1 o)
    (d : a.2.2 = a.1 o) (g : ∀ i, a.2.1 i = a.2.1 o) :
    rule o a = 0 ∧ weight o a = 0 := by
  have u : difference o a.2.1 = 0 := by
    have e' : a.2.1 = fun _ => a.2.1 o := funext g
    unfold difference
    rw [e']
    simp
  have f : rule o a = 0 := by rw [rule,d,u,sub_self,sub_zero]
  refine ⟨f,?_⟩
  rw [score o e f,d,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,
    variance_eq o _ u,Finset.sum_eq_zero]
  intro i _
  simp [g i]


end
end Ledger.Copy
