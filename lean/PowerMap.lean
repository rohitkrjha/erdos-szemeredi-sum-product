import VisibleMap
import TraceBlock

/- Chapter 7. Regroup a product of all local maps by site. This is a permutation of the factors and uses no change to the input coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 1780000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}

def repeatMap (v : R → X × Y → ℤ) (l : ℕ) (s : R) (z : (Fin l → X) × (Fin l → Y)) :=
  ∏ j, v s (z.1 j,z.2 j)

variable {D : Finset R} {v : R → X × Y → ℤ}

lemma repeat_local (h : ∀ s, (P.prod (Q.map i)).At s (v s)) (l : ℕ) (s : R) :
    ((P.pow l).prod ((Q.pow l).map i)).At s (repeatMap v l s) := by
  rw [← Board.send_power]
  intro x y e
  exact Finset.prod_congr rfl fun j _ => h s _ _ ⟨e.1 j,e.2 j⟩

lemma repeat_size (h : ∀ s ∈ D, ∀ x, |(v s x:ℝ)| ≤ exp a) (l : ℕ) :
    ∀ s ∈ D, ∀ x, |(repeatMap v l s x:ℝ)| ≤ exp (a*l) := by
  intro s hs x
  rw [repeatMap,Int.cast_prod,mul_comm,Real.exp_nat_mul]
  have z := bound_prod (D:=Finset.univ) (u:=fun j : Fin l => (v s (x.1 j,x.2 j):ℝ))
    (fun j _ => h s hs _)
  simpa only [Finset.card_univ,Fintype.card_fin,Real.exp_nat_mul] using z

lemma repeat_eq [Fintype X] {f : X → ℤ} {z : Y → ℤ} {c : ℝ}
    (h : ∀ y, (z y:ℝ) = c * act f (fun x => (intMap v D x:ℝ)) y)
    (l : ℕ) (y : Fin l → Y) :
    ((tpow z l y:ℤ):ℝ) = c^l * act (tpow f l) (fun x => (intMap (repeatMap v l) D x:ℝ)) y := by
  simp only [tpow_apply,Int.cast_prod,h,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  congr 1
  simp only [act]
  rw [Fintype.prod_sum (κ:=fun _ : Fin l => X)
    (fun j x => (f x:ℝ) * (intMap v D (x,y j):ℝ))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.prod_mul_distrib,Int.cast_prod,tpow_apply,intMap,repeatMap]
  rw [Finset.prod_comm (s:=Finset.univ) (t:=D)]

end Ledger.Lift

end

