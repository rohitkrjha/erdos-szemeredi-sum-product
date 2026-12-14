import ScaledRows
import BoundedHeight
import ListsToMixed

/- The only remaining sparsity statement involves rational integer matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 810000
namespace FreeRows
noncomputable section

open Classical Finset ScaledRows IntegerRows ResidueSupport FrameVectors
open ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm

variable {m d n M A B K : ℕ} {W C θ : ℝ}
variable {F : Type} [Field F] [NumberField F] {E : Finset F}

/-- Integers in fixed dimension, with arbitrary polynomial tests and arbitrarily large weight. -/
def RichRows (m d n M A : ℕ) (θ : ℝ) :=
  ∀ B : ℕ, ∃ W : ℝ, (B:ℝ) ≤ W ∧ ∃ S : Row m → Prop,
    Tests S B ∧ (∀ a, S a → a none ≠ 0 ∧ ∀ j, |(a j:ℝ)| ≤ Real.exp (A*W)) ∧
    Strong S d n M W θ

def Sparse : Prop :=
  ∀ d A : ℕ, 0 < d → 0 < A → ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
    ∃ n : ℕ, 0 < n ∧ ∀ M m : ℕ, m+1 ≤ d → ¬RichRows m d n M A θ

def BoundedLists (d n M : ℕ) (C θ : ℝ) :=
  ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
    ∀ E : Finset F, HasLists E d n M C θ → E.card ≤ B

lemma from_family {b : Option (Fin m) → F} {D : ℕ} {R : ℝ}
    (h : RowFamily E d m n M R W θ b D)
    (ht : FieldTests b D E B) (ha : R+1 ≤ A) (hw : (B:ℝ) ≤ W) :
    ∃ S : Row m → Prop,
      Tests S B ∧ (∀ a, S a → a none ≠ 0 ∧ ∀ j, |(a j:ℝ)| ≤ Real.exp (A*W)) ∧
      Strong S d n M W θ := by
  refine ⟨_,row_tests h hw ht,?_,?_⟩
  · intro a h'
    obtain ⟨⟨z,_,hnz,_⟩,hb⟩ := h'
    exact ⟨hnz,fun j => (hb j).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ha ((Nat.cast_nonneg _).trans hw)))⟩
  intro I _ _ a ha
  exact h.strength I a (fun i => (ha i).1)

lemma rich (h : ¬ BoundedLists d n M C θ) (hC : 0 < C)
    (ht : 0 < θ) (ht' : θ ≤ 1) (hn : 0 < n)
    (hK : 16*d*C ≤ K*θ) (hk : 0 < K) (ha : factor d C K+1 ≤ A) :
    ∃ m, m+1 ≤ d ∧ RichRows m d n M A θ := by
  by_contra! hno
  have he (i : Fin d) : ¬ RichRows i.val d n M A θ := hno _ i.isLt
  unfold RichRows at he
  push Not at he
  choose B hB using he
  choose N hN using fun i => field_tests (Option (Fin i.val)) (B i)
  let R := univ.sup B + 1
  let L := univ.sup N + BoundedHeight.count d C R
  unfold BoundedLists at h
  push Not at h
  obtain ⟨F,_,_,hf,E,⟨S,U,r,P,hL⟩,hc⟩ := h L
  have hw : (R:ℝ) < wt S r := by
    by_contra! hv
    exact (not_le.mpr hc) ((BoundedHeight.bounded hL hC.le hf hv).trans (Nat.le_add_left _ _))
  have hw1 : 1 ≤ wt S r := le_trans (by unfold R; norm_cast; omega) hw.le
  obtain ⟨m,b,D,hm⟩ := family hL hC.le hf ht ht' hn hK hk hw1
  let i : Fin d := ⟨m,hm.dim⟩
  obtain ⟨H,hb⟩ := hm.frame
  have hsize : N i ≤ E.card :=
    ((Finset.le_sup (f := N) (mem_univ i)).trans (Nat.le_add_right _ _)).trans hc.le
  have hwt : (B i:ℝ) ≤ wt S r := (Nat.cast_le.mpr
    ((Finset.le_sup (f := B) (mem_univ i)).trans (Nat.le_succ _))).trans hw.le
  obtain ⟨T,hT,hx,hs⟩ := from_family hm ((hN i).2 F E b H D hb hm.pos hsize) ha hwt
  exact hB i _ hwt T hT hx hs

theorem short (h : Sparse) : ListsToMixed.Short := by
  intro d hd C θ hC ht ht'
  obtain ⟨K,hK⟩ := exists_nat_gt (16*d*C/θ)
  have hk : 0 < K := Nat.cast_pos.mp (lt_trans (by positivity) hK)
  obtain ⟨A,ha⟩ := exists_nat_gt (max 0 (factor d C K+1))
  obtain ⟨ha0,ha⟩ := max_lt_iff.mp ha
  obtain ⟨n,hn,hN⟩ := h d A hd (Nat.cast_pos.mp ha0) θ ht ht'
  refine ⟨n,hn,?_⟩
  intro M
  change BoundedLists d n M C θ
  by_contra hno
  obtain ⟨m,hm,hr⟩ := rich hno hC ht ht' hn ((div_lt_iff₀ ht).mp hK).le hk ha.le
  exact hN M m hm hr

theorem mixed_and_iterated (h : Sparse) :
    ∃ N₀, SumProductWith N₀ ∧ ManyFoldWith (MixedIterations.transfer N₀) :=
  ListsToMixed.asymptotic_both (short h)
end
end FreeRows
