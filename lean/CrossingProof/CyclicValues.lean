import CrossingProof.ClosedWords

/- Chapter 8. §8.3. A balanced word has a potential on the corners. Summing the signed area by parts gives a linear functional of a second balanced word. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Euler

open Function
variable {n : ℕ}

lemma cycle_induction [NeZero n] {P : Fin n → Prop} (start : P 0)
    (step : ∀ i, P i → P (i+1)) (i : Fin n) : P i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    exact Fin.induction start (fun j e => by simpa [Fin.coeSucc_eq_succ] using step j.castSucc e) i

lemma potential_exists [NeZero n] (x : Fin n → ℚ) (h : ∑ i, x i = 0) :
    ∃ c : Fin n → ℚ, ∀ i, c (i+1) - c i = x i := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    let c : Fin (n+1) → ℚ := Fin.induction 0 fun i r => r+x i.castSucc
    have e (i : Fin n) : c (i.castSucc+1) - c i.castSucc = x i.castSucc := by
      simp [c,Fin.coeSucc_eq_succ]
    refine ⟨c,Fin.lastCases ?_ e⟩
    have z : ∑ i, (c (i+1)-c i) = ∑ i, x i := by
      rw [Finset.sum_sub_distrib,h,sub_eq_zero]
      exact Equiv.sum_comp (Equiv.addRight 1) c
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc x] at z
    simp only [e] at z
    exact add_left_cancel z

lemma summation (x y c : Fin (n+1) → ℚ)
    (h : ∀ i : Fin n, c i.succ - c i.castSucc = x i.castSucc) :
    area (List.ofFn (pair x y)) + (2*c 0 + ∑ i, x i)*(∑ i, y i) =
      ∑ i, (2*c i + x i)*y i := by
  induction n with
  | zero => simp [area,wedge,pair]
  | succ n ih =>
    have tail := ih (x ∘ Fin.succ) (y ∘ Fin.succ) (c ∘ Fin.succ) (fun i => h i.succ)
    have first : c (Fin.succ 0) - c 0 = x 0 := h 0
    rw [show pair (x ∘ Fin.succ) (y ∘ Fin.succ) = (fun i => (x i.succ,y i.succ)) from rfl] at tail
    simp only [comp_apply] at tail
    rw [List.ofFn_succ,area_cons,List.sum_ofFn,Fin.sum_univ_succ x,Fin.sum_univ_succ y,
      Fin.sum_univ_succ (fun i => (2*c i + x i)*y i)]
    simp only [wedge,Prod.fst_sum,Prod.snd_sum,pair]
    linear_combination tail - 2 * (∑ i, y (Fin.succ i)) * first

lemma area_formula [NeZero n] (x y c : Fin n → ℚ)
    (hc : ∀ i, c (i+1) - c i = x i) (hy : ∑ i, y i = 0) :
    area (List.ofFn (pair x y)) = ∑ i, (2*c i + x i) * y i := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    simpa only [hy,mul_zero,add_zero] using
      summation x y c (fun i => by simpa [Fin.coeSucc_eq_succ] using hc i.castSucc)

end SumProductProof.Map.Euler

end

