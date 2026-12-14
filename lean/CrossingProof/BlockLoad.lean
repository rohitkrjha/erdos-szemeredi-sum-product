import CrossingProof.Histogram
import CrossingProof.CutGoal

/- Chapter 8. §8.3. The integer load is Q times the external degree plus the size. Its initial bound and its exact total include isolated vertices. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator

open Finset
variable {V I : Type} [DecidableEq I] [Fintype V] [Fintype I] {G : Map V} {p n : V → I} {Q : ℕ} {f : I → I}

lemma degree_le (G : Map V) (p : V → I) (i) : degree G p i ≤ 4*vol p i := by
  rw [degree_eq,vol,mul_sum]
  refine sum_le_sum fun v _ => ?_
  split
  · have g : (∑ _t : Port, (1:ℕ)) = 4 := by simp [Port]
    rw [mul_one]
    apply le_trans _ g.le
    apply sum_le_sum
    intro t _
    split <;> decide
  simp

lemma sum_degree (G : Map V) (p : V → I) : ∑ i, degree G p i = G.cross p := by
  simp_rw [degree_eq]
  rw [sum_comm,Map.cross,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,
    Fintype.sum_prod_type]
  simp only [sum_ite_eq,mem_univ,↓reduceIte]

lemma sum_vol (p : V → I) : ∑ i, vol p i = Nat.card V := by
  unfold vol
  rw [sum_comm]
  simp [Nat.card_eq_fintype_card]

lemma sum_load (G : Map V) (p : V → I) (Q : ℕ) :
    ∑ i, load G p Q i = Q*G.cross p + Nat.card V := by
  unfold load
  rw [sum_add_distrib,← mul_sum,sum_degree,sum_vol]

lemma load_singleton (G : Map V) (n : V → I) (hn : Function.Injective n) (Q : ℕ) (i) :
    load G n Q i ≤ Q*4+1 := by
  have v : vol n i ≤ 1 := by
    rw [vol_card,Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr
      ⟨fun x y => Subtype.ext (hn (x.2.trans y.2.symm))⟩
  have a := degree_le G n i
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) v

structure Step (G : Map V) (p : V → I) (Q : ℕ) (f : I → I) : Prop where
  idem : ∀ i, f (f i) = f i
  heavy : ∀ i, f i ≠ i → 0 < wt G p i (f i) ∧ load G p Q i ≤ 64*Q*wt G p i (f i)
  light : ∀ i j, f i = i → f j = j → 64*Q*wt G p i j ≤ load G p Q i

end SumProductProof.Separator

end

