import SymmetricMeans

/- Cost control under a uniform displacement of each active leg. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S I J R : Type} {p : Tariff S} {q : Tariff R} {U : Pack I}
    {f g : I → S} {δ ε a b c : ℝ}

def Pack.rangeSet (W : Pack I) := W.B.finite_supp.toFinset
@[simp] lemma Pack.mem_rangeSet (W : Pack I) (i : I) : i ∈ W.rangeSet ↔ i ∈ W.B.supp :=
  Set.Finite.mem_toFinset _
def Pack.modulus (W : Pack I) : ℝ := W.rangeSet.card * log (Nat.card W.X)

lemma Pack.modulus_nn (W : Pack I) : 0 ≤ W.modulus :=
  mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (Nat.card_pos (α:=W.X))))

lemma Tariff.motion (p : Tariff S) (W : Pack I) (f g : I → S)
    (h : ∀ i ∈ W.rangeSet, p.gap (f i) (g i) ≤ δ) :
    (p.pull g).cost W ≤ (p.pull f).cost W + W.modulus*δ := by
  have e := p.move W (f:=f) (g:=g) (D:=W.rangeSet) (fun i u v => (v ((W.mem_rangeSet i).mpr u)).elim)
  apply e.trans
  apply add_le_add le_rfl
  have b := Finset.sum_le_sum h
  rw [Finset.sum_const,nsmul_eq_mul] at b
  apply (mul_le_mul_of_nonneg_right b (Real.log_nonneg
    (by exact_mod_cast (Nat.card_pos (α:=W.X)) : (1:ℝ) ≤ Nat.card W.X))).trans_eq
  unfold Pack.modulus
  ring

lemma Tariff.weighted_motion (p : Tariff S) (W : Pack I) (f g : I → S)
    (ha : 0 < a) (h : ∀ i ∈ W.rangeSet, a*p.gap (f i) (g i) ≤ δ) :
    a*(p.pull g).cost W ≤ a*(p.pull f).cost W + W.modulus*δ := by
  have e := p.motion W f g (δ:=δ/a) fun i hi => (le_div_iff₀' ha).mpr (h i hi)
  apply (mul_le_mul_of_nonneg_left e ha.le).trans_eq
  field_simp

lemma Tariff.constant [Nonempty I] (p : Tariff S) (s : S) (A : Menu I) :
    p.pull (fixed I s) A = 0 :=
  Tariff.zero_of_gap _ (Classical.arbitrary I) (fun i => by rw [Tariff.pull_gap];exact p.gap_self _) A


end
end Ledger
