import RootBounds

/- Chapter 7. The highest power reduces to a fixed integer linear combination of lower powers, uniformly at all the selected roots. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}

open Polynomial

lemma highest (d : ℕ) :
    ∃ a : Fin (d+1) → ℤ, ∀ i, pt d i ^ (d+1) = ∑ j, pt d i ^ j.val * (a j:ℝ) := by
  let b (j : Fin (d+1)) : ℤ := 4*j.val
  let P : ℤ[X] := ∏ j, (X - C (b j))
  have m : P.Monic := monic_prod_X_sub_C b _
  have e : P.natDegree = d + 1 := by
    unfold P
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  have k : P.coeff (d+1) = 1 := e ▸ m.coeff_natDegree
  refine ⟨fun j => (if j = 0 then 1 else 0) - P.coeff j.val,fun i => ?_⟩
  have t : P.eval₂ (Int.castRingHom ℝ) (pt d i) = 1 := by
    unfold P
    rw [eval₂_finsetProd]
    simpa [b,ctr,testPoly] using eq_one i
  rw [eval₂_eq_sum_range,e,Finset.sum_range_succ,k,map_one,one_mul,
    ← Fin.sum_univ_eq_sum_range] at t
  simp only [Int.cast_sub,apply_ite,Int.cast_one,Int.cast_zero,mul_sub,mul_one,mul_zero,
    Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Fin.val_zero,pow_zero]
  rw [eq_sub_iff_add_eq'.mpr t]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm ..

end Ledger.Lift

end

