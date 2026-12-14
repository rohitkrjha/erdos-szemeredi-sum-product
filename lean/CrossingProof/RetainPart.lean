import CrossingProof.VolumeShare

/- Chapter 8. §8.4. For a part meeting a terminal the terminal budget covers every level-zero vertex. Otherwise a positive old level pays for all at most K residual vertices. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params

open CutDeck
variable (p : Params)
variable {D : Type} {b : ℕ} {U : CutDeck b D p.rate p.K} {w Z n : ℕ}

lemma cooled_shrink (d : U.Desc) (hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)) :
    4*p.a * (p.cooled d).mass p.q ≤ d.mass p.q + 4*p.a*p.K*d.terms := by
  let _ := Fintype.ofFinite d.W.V
  let g (v : d.W.V) := U.heat (d.row v)
  let c := 4*p.a*(p.K+1)
  have old : d.mass p.q = ∑ v, p.q ^ g v := by
    rw [Desc.mass,Knit.mass,← d.tab_row,Multiset.map_tab,Multiset.sum_tab]
  have one (v) : c * p.q^(g v-1) ≤ p.q^g v + c := by
    cases g v with
    | zero => simp
    | succ t =>
      rw [Nat.succ_sub_one,pow_succ']
      exact (Nat.mul_le_mul_right _ p.order_small).trans (Nat.le_add_right ..)
  have all : c * (p.cooled d).mass p.q ≤ d.mass p.q + c*p.K := by
    change c * (Multiset.tab fun v => p.q^(g v-1)).sum ≤ _
    rw [old,Multiset.sum_tab,Finset.mul_sum]
    apply (Finset.sum_le_sum (s:=Finset.univ) fun v _ => one v).trans
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
      Fintype.card_eq_nat_card,d.card,mul_comm d.size]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ d.small) _
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos p.K)
  rw [mul_right_comm (4*p.a)]
  apply all.trans
  rw [add_mul]
  rcases hf with h|⟨v,h⟩
  · refine Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) ?_
    unfold c
    rw [mul_right_comm _ (p.K+1)]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h)
  have a : c ≤ d.mass p.q := by
    rw [old]
    refine p.order_small.trans ((Nat.le_self_pow (show g v ≠ 0 from h.ne') _).trans ?_)
    exact Finset.single_le_sum (f:=fun i => p.q^g i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have := Nat.mul_le_mul_right p.K a
  rw [Nat.mul_succ]
  omega

lemma cooled_bounds (h : Ready U w Z n) (d : U.Desc)
    (hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)) :
    p.AltBounds w (p.cooled d) where
  lower := by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)
  upper := by change (0:ℤ) ≤ _; positivity
  size := d.card.trans_le (Nat.le_mul_of_pos_left _ (by decide))
  heat v := (Nat.sub_le _ _).trans (h.heat _)
  small v := p.wide h _
  states v := by
    refine (h.states (d.row v)).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul ?_
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))))
    change U.heat (d.row v)+1 ≤ 1000*(U.heat (d.row v)-1+1)
    omega
  shrink := (p.cooled_shrink d hf).trans (by unfold allowance; omega)

end SumProductProof.Grammar.Params

end

