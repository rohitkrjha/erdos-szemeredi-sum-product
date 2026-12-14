import SpacedRows
import MatrixSavings

/- Produce tests for one chosen sample. All parameters precede the
heights and the large characteristic. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace IntegerTests
noncomputable section
open Classical Finset ResidueCharts IntegerScales SpacedRows MatrixSavings
open PatternModuli PatternProbes LabelSelection ProbeSamples TaylorProbes
open IntegerDigits IntegralExpressions FreeRows
open ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm

variable {I : Type} [Fintype I]
variable {m M d A K b n N s T J₀ : ℕ} {W θ Λ : ℝ}
variable {hk : 2*(8*(b+4+1)+16+(M+m+1)) ≤ Fintype.card I}

abbrev budget (r s : ℕ) := width r s * (s+1)
abbrev rdim (I : Type) [Fintype I] (m : ℕ) := Fintype.card (Address I m)

lemma certify_all {x : Fin N → SpacedRows.many I M m A n K → ℤ}
    (hx : ∀ i, ExactAt (packet hk A n K) (x i))
    (hc : Often (fun p _ k _ _ _ => Core (charts hk) s T (b+4)
      (fun i => values (packet hk A n K).V (x i)) p k))
    {J : ℕ} (hm : T ∣ J) (hf : Fintype.card (SpacedRows.many I M m A n K) ≤ J) :
    Often (fun p _ k _ _ _ => Certified x
      (matrices (packet hk A n K) (digits A K) (digits (aux A n) K) b J ((s+1)*J) x)
      s (J*p^s) (budget (rdim I m) s*(J*p^s)) p k) := by
  apply hc.mono
  intro p hp k h1 h2 h3 h
  obtain ⟨u,hu⟩ := dvd_mul_of_dvd_right hm (s+1)
  have hc' := repeat_core _ h u
  rw [← hu] at hc'
  have hw : Fintype.card (SpacedRows.many I M m A n K) ≤ (s+1)*J :=
    hf.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hv : ValidCode (packet hk A n K) (digits A K) (digits (aux A n) K) :=
    valid (digit_ineq ..)
  have he := from_core hv hx le_rfl hw hc'
  exact Certified.mono he le_rfl (le_of_eq (by unfold budget rdim; ring))

abbrev cap (I : Type) [Fintype I] (M m A n K s J₀ : ℕ) :=
  ceiling (Pattern I M) (Fintype.card (SpacedRows.many I M m A n K))
    (ProbeSamples.slope (rdim I m) (digits (aux A n) K) s J₀)

lemma tests (ha : 0 < A) (hd : 0 < d) (hn : Large d A n θ)
    (hb : 2 ≤ b) (hbr : b ≤ rdim I m) (hr : rdim I m+1 ≤ 130*b*(d+2))
    (hK : 0 < K) (hW : 0 < W) (hJ : 0 < J₀) (hT : T ∣ J₀)
    (hf : Fintype.card (SpacedRows.many I M m A n K) ≤ J₀)
    (h : Collection hk A n d K N s T θ W Λ) :
    ∃ (x : Fin N → SpacedRows.many I M m A n K → ℤ) (H : Fin N → ℝ), Separated H W Λ ∧
      (∀ i j, |(x i j:ℝ)| ≤ Real.exp (3*(H i/K))) ∧
      ∀ t : ℕ, 0 < t → Batch (Pattern I M) x H s (budget (rdim I m) s)
        (J₀*t) (cap I M m A n K s J₀) (fraction A n) := by
  obtain ⟨u,x,g,hu,hu',hx,he,he',hp,hg,hc⟩ := h
  have ha' := (aux_large A n).2.2
  let r := rdim I m
  let H (i : Fin N) := height s r (aux A n) (u i)
  refine ⟨x,H,ordered s r ha' hW.le (fun i => (hu i).1) hu',
    fun i j => label_size s r hK (hu i).2 ha' (hx i j),?_⟩
  intro t ht
  let J := J₀*t
  let L := (s+1)*J
  have hj : J ≤ L := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hl := digit_ineq A n K
  have hd' := dimensions (β := Pattern I M) hf hJ (t := t)
    (length_le (s := s) (J₀ := J₀) hl (Nat.succ_pos _) hbr)
  let S := matrices (packet hk A n K) (digits A K) (digits (aux A n) K) b J L x
  refine ⟨_,_,inferInstance,inferInstance,S,hd'.1,hd'.2.1,hd'.2.2,?_,?_,?_,?_,?_⟩
  · exact fun i l k hl a q v => disjoint _ _ _ hl a q v
  · intro i l a q
    rw [show (((J₀*t):ℕ):ℝ)*H i = (L:ℝ)*scale r (aux A n) (u i) from
      (equal J s r (aux A n) (u i)).symm]
    exact ProbeSize.bound (c := charts hk) (hx i) hK (hu i).2 hbr hj ha' l hl (fun _ => le_rfl) a q
  · intro i a q
    rw [show fraction A n * (((J₀*t:ℕ):ℝ)*H i) = (L:ℝ)*scale r A (u i) from
      (scaled J s r A n (u i)).symm]
    exact ProbeSize.bound (c := charts hk) (hx i) hK (hu i).2 hbr hj ha none le_rfl
      (fun h => (h rfl).elim) a q
  · intro i
    refine ⟨b*L-J,g i,hp i,?_,saving' s J (hW.le.trans (hu i).1) hd hn (hg i) hb hr⟩
    intro l a q
    rw [← he' i l]
    exact ProbeSize.divisibility (b := b) (T := L) (C := packet hk A n K) l a q
  exact certify_all he hc (dvd_mul_of_dvd_left hT t) (hf.trans (Nat.le_mul_of_pos_right _ ht))

lemma rdim_eq (k m : ℕ) : rdim (Fin k) m = k*(m+2) := by
  simp [rdim,Address,Nat.add_assoc]

lemma dim_arith (hb : 2 ≤ b) (hm : m+1 ≤ d) :
    b ≤ rdim (Fin (128*b)) m ∧ rdim (Fin (128*b)) m + 1 ≤ 130*b*(d+2) := by
  rw [rdim_eq]
  constructor
  · nlinarith
  nlinarith [Nat.mul_le_mul_left b hm]

end
end IntegerTests
