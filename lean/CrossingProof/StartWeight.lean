import CrossingProof.InitialStates
import CrossingProof.Volume

/- Chapter 8. §8.4. The initial grammar exactly evaluates each panel at fixed terminal bits and satisfies all four size and width invariants. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Init

open Function
variable {b n w u K Z : ℕ} (S : Slab b)
variable (hb : 0 < b) (hs : S.Small n u)

lemma value (x : Fin b → Bool) :
    S.value x = ∑ c : (kit S hb hs).Cfg x, (kit S hb hs).weight c.rows := by
  let _ := Fintype.ofFinite S.V
  let _ := Fintype.ofFinite (Assignment S)
  rw [Slab.value,finsum_eq_sum_of_fintype]
  trans ∑ a : Assignment S, if Good S x a then ∏ᶠ v, (S.rule v).wt (a v) else 0
  · exact Finset.sum_congr rfl fun _ _ => by congr!
  rw [← Finset.sum_filter, Finset.sum_subtype (p:=Good S x) _ (by simp)]
  refine Fintype.sum_equiv (equiv S hb hs x) _ _ (fun a => ?_)
  change _ = (kit S hb hs).weight (Multiset.tab (tile S a.val))
  erw [Kit.weight,Multiset.map_tab,Multiset.prod_tab,finprod_eq_prod_of_fintype]
  rfl

lemma size {x} (c : (kit S hb hs).Cfg x) : c.rows.card ≤ n := by
  erw [← Multiset.card_map Sigma.fst,rows_map S hb hs,Multiset.card_tab]
  exact hs.size
lemma mass {x} (q : ℕ) (c : (kit S hb hs).Cfg x) :
    (kit S hb hs).mass q c.rows ≤ n := by
  apply le_trans _ (size S hb hs c)
  simp [Knit.mass,kit]
lemma cost (m : Multiset (kit S hb hs).R) : (kit S hb hs).cost m = 0 := by
  change Multiset (R S) at m
  simp only [Knit.cost,kit]
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons a m ih => rw [Multiset.map_cons,Multiset.sum_cons,zero_add,ih]

lemma well (h : n * 2^u ≤ 2^w) : Well (kit S hb hs) K w Z n where
  size := size S hb hs
  heat _ := Nat.zero_le _
  charge _ _ := by change |(0 : ℤ)| ≤ _; simp
  records j := by
    have a : Nat.card (R S) ≤ n*2^u := card_semidirect hs.size (fun v => (hs.small v).card)
    exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans (a.trans
      (h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left w (by omega)))))

def gate : CostGate Unit := ⟨fun _ => 1,fun _ => 0,()⟩

end SumProductProof.Grammar.Init

end

