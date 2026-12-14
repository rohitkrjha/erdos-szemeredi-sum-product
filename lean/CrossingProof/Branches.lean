import CrossingProof.NarrowCuts
import CrossingProof.Precision

/- Chapter 8. §8.2. Flatten a finite tree of expansions. The number of leaves is controlled before taking sums. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch.Polygon

open Crossing
variable {N w s C : ℕ} {P : Polygon N w s}
variable {n m d : ℕ}

def Approx (P : Polygon N w s) (n d : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (t : I → Piece s),
    Fintype.card I ≤ 2^d ∧ (∀ i, (t i).small (1000*w)) ∧
    ∀ x, Almost n (P.eval x) (∑ i, (t i).term x)

lemma Approx.leaf (u : Thin P.eval (100*w) (List.ofFn id)) (a : P.Small C)
    (h : 2*C*w+1 ≤ 2^d) : P.Approx n d := by
  obtain ⟨t,hb,_,eq⟩ := u.expand 0 _ a.eval_bound
  refine ⟨_,inferInstance,t,by simpa only [Fintype.card_fin] using h,
    fun i => (hb i).mono (by omega),fun x => ?_⟩
  rw [← eq,zpow_zero,one_mul]
  exact Almost.refl .. 

lemma Approx.join {I : Type} [Fintype I] {b c h : ℕ} (e : I → ℤ)
    (Q : I → Polygon N w s)
    (en : ∀ i, |e i| ≤ h) (card : Fintype.card I ≤ 2^b)
    (fc : ∀ i, (Q i).Approx m c)
    (fe : ∀ x, Almost (n+1) (P.eval x) (∑ i, (2:ℝ)^e i * ((Q i).eval x : ℝ)))
    (dc : b+c ≤ d) (loss : h+(b+(n+1)) ≤ m) :
    P.Approx n d := by
  choose J inst t ct st et using fc
  let addE (i : I) (p : Piece s) := { p with e := e i + p.e }
  let u (ij : Sigma J) := addE ij.1 (t ij.1 ij.2)
  refine ⟨Sigma J,inferInstance,u,?_,fun ij => st ij.1 ij.2,fun x => ?_⟩
  · rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _i : I, 2^c := Finset.sum_le_sum fun i _ => ct i
      _ = Fintype.card I * 2^c := by simp
      _ ≤ 2^b * 2^c := Nat.mul_le_mul_right _ card
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) dc
  apply (fe x).trans
  rw [Fintype.sum_sigma]
  apply Almost.sum card
  intro i
  have ueq (j : J i) : (u ⟨i,j⟩).term x = (2:ℝ)^e i * (t i j).term x := by
    simp only [u,addE,Piece.term,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),mul_assoc]
    rfl
  simp only [ueq,← Finset.mul_sum]
  obtain ⟨lo,hi⟩ := abs_le.mp (en i)
  exact (et i x).scale ((Above.pow _).mono lo) ((Below.pow _).mono hi) loss

end SumProductProof.Patch.Polygon

end

