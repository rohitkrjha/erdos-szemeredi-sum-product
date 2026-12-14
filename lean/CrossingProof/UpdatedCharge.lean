import CrossingProof.ChoosePatches

/- Chapter 8. §8.4. Part costs and mass are sums over at most K bounded records. The exponent shift, old volume and low penalty all fit in the current charge reserve. -/
set_option autoImplicit false
set_option maxHeartbeats 1720000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params.Correct

open CutDeck
variable {p : Params} {D : Type} {b w Z n : ℕ} {U : CutDeck b D p.rate p.K}
variable {G : CostGate D} {A : U.Catalog (Extended D)} (h : p.Correct w Z n G A)
include h

lemma desc_mass (d : U.Desc) : d.mass p.q ≤ p.K * p.q^p.K := by
  let _ := Fintype.ofFinite d.W.V
  rw [Desc.mass,Knit.mass,← d.tab_row,Multiset.map_tab,Multiset.sum_tab]
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Nat.pow_le_pow_right p.qpos (h.ready.heat (d.row i))).trans
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_eq_nat_card,d.card]
  exact Nat.mul_le_mul_right _ d.small

lemma desc_cost (d : U.Desc) (i : D) : |d.cost i| ≤ (p.K:ℤ)*Z := by
  let _ := Fintype.ofFinite d.W.V
  rw [Desc.cost,Knit.cost,← d.tab_row,Multiset.map_tab,Multiset.sum_tab,Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun v _ =>
    h.ready.charge (d.row v) i).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_eq_nat_card,d.card]
  exact_mod_cast Nat.mul_le_mul_right Z d.small

lemma charge_bound (hz : p.buffer w ≤ Z) (d : U.Desc) (i : A.J d) (f : Extended D) :
    |A.charge d i f| ≤ ((p.K:ℤ)+2)*Z := by
  unfold buffer at hz
  have a : (p.H+p.M)*patchBits w ≤ Z := by omega
  have e : |(A.alt d i).e| ≤ Z := by
    apply abs_le.mpr
    refine ⟨le_trans ?_ (h.alt d i).lower,(h.alt d i).upper.trans (by exact_mod_cast a)⟩
    rw [neg_mul,neg_le_neg_iff]
    exact_mod_cast (Nat.mul_le_mul_right (patchBits w)
      (p.LH.trans (Nat.le_add_right _ p.M))).trans a
  have m := h.desc_mass d
  have low : (p.B:ℤ)*p.low w (A.alt d i).e ≤ p.B := by
    exact_mod_cast (Nat.mul_le_mul_left _ (p.low_le_one w (A.alt d i).e)).trans (Nat.mul_one _).le
  have nn : (0:ℤ) ≤ p.K*Z := by positivity
  rw [h.charge,tariff,add_mul]
  refine four_bound (fun l => (h.desc_cost d l).trans (by omega)) ?_ ?_ ?_ ?_ _
  · rw [abs_of_nonneg (by positivity)]; omega
  · rw [abs_neg]; exact (h.desc_cost ..).trans (by omega)
  · rw [abs_of_nonneg (by positivity)]; omega
  exact (abs_add_le ..).trans (add_le_add (h.desc_cost ..) (e.trans (by omega)))

end SumProductProof.Grammar.Params.Correct

end

