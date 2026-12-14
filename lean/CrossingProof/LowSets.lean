import CrossingProof.DyadicBounds

/- Chapter 8. §8.4. Group all choices with the same set of low shifts before taking an absolute value. Inside each fiber the choices are independent again. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
open Classical
namespace SumProductProof

open Finset
variable {I : Type}
variable [Fintype I] [DecidableEq I] {J : I → Type} [∀ i, Fintype (J i)]
variable (f : (i : I) → J i → ℝ) (low : (i : I) → J i → Prop) [∀ i, DecidablePred (low i)]

def lowSet (j : ∀ i, J i) := univ.filter fun i => low i (j i)

lemma group_lowSet (S : Finset I) :
    (∑ j : ∀ i, J i with lowSet low j = S, ∏ i, f i (j i)) =
      ∏ i, ∑ j with (low i j ↔ i ∈ S), f i j := by
  simp only [sum_filter,Fintype.prod_sum,Fintype.prod_ite_zero]
  refine sum_congr rfl fun j _ => ?_
  simp [lowSet,Finset.ext_iff]

lemma tail_bound (bad : Finset I → Prop) [DecidablePred bad] (a cost b : ℤ)
    (lo : ∀ i, |∑ j with low i j, f i j| ≤ 2^(a-cost))
    (hi : ∀ i, |∑ j with ¬low i j, f i j| ≤ 2^a)
    (fee : ∀ S, bad S → (Fintype.card I:ℤ)*(a+1) - S.card * cost ≤ b) :
    |∑ j : ∀ i, J i with bad (lowSet low j), ∏ i, f i (j i)| ≤ 2^b := by
  let m := Fintype.card I
  let u := univ.filter fun j => bad (lowSet low j)
  have fiber (S) (h : bad S) :
      u.filter (fun j => lowSet low j = S) = univ.filter (fun j => lowSet low j = S) := by
    ext j
    simp [u]
    exact fun e => e.symm ▸ h
  have part (S) (h : bad S) :
      |∑ j ∈ u with lowSet low j = S, ∏ i, f i (j i)| ≤ 2^(b-m) := by
    rw [fiber S h,group_lowSet]
    apply abs_prod_le_two_zpow (e:=fun i => a - if i ∈ S then cost else 0)
    · intro i _
      by_cases e : i ∈ S
      · simpa [e] using lo i
      simpa [e] using hi i
    rw [sum_sub_distrib,← sum_filter]
    simpa using show (Fintype.card I : ℤ)*a - S.card * cost ≤ b - m by
      dsimp [m]; linarith [fee S h]
  rw [← sum_fiberwise_of_maps_to (t:=univ.filter bad) (g:=lowSet low)
    (fun j hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩)]
  refine abs_sum_le_two_zpow (b:=m) (fun S h => part S (mem_filter.mp h).2) ?_ (by omega)
  simpa [m] using card_le_card (filter_subset bad univ)

end SumProductProof

end

