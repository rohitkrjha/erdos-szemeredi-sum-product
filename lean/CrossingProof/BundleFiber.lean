import CrossingProof.NumericalLayer
import CrossingProof.ExactRefinement

/- Chapter 8. §8.4. Distribute the finite product of sums over numerical lifts. A nonzero product supplies a simultaneous lift for the volume estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

variable {I D : Type} [Fintype I] {b : I → ℕ} {x : ∀ i, Fin (b i) → Bool}
variable {G : CostGate D} {j : ℤ} {q N : ℕ} {P : ℤ → Prop}

lemma Grammar.sum_pi_fiber {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    {A : Type*} [AddCommMonoid A] (π : ∀ i, Y i → X i) (g : (∀ i, Y i) → A) :
    ∑ y, g y = ∑ x : ∀ i, X i, ∑ y : ∀ i, {y // π i y = x i}, g (fun i => (y i).1) := by
  let separate : ((x : ∀ i, X i) × (∀ i, {y // π i y = x i})) ≃
      ∀ i, (x : X i) × {y // π i y = x} :=
    ⟨fun u i => ⟨u.1 i,u.2 i⟩,fun p => ⟨fun i => (p i).1,fun i => (p i).2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [← (separate.trans (Equiv.piCongrRight fun i => Equiv.sigmaFiberEquiv (π i))).sum_comp,
    Fintype.sum_sigma]
  rfl

lemma Deck.bundle_eq (L : ∀ i, Deck (b i) D) (C : CostGate D)
    (x : ∀ i, Fin (b i) → Bool) (j : ℤ) :
    bundleValue (fun i => (L i).full) C x j =
      ∑ c : ∀ i, (L i).Cfg (x i),
        C.coeff j (∑ i, (L i).cost (c i).rows) * ((∏ i, (L i).weight (c i) : ℤ) : ℝ) := by
  unfold bundleValue
  rw [Grammar.sum_pi_fiber (π:=fun i => (L i).proj.cfg)]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [Deck.weight,finsum_eq_sum_of_fintype]
  rw [Fintype.prod_sum,Int.cast_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have eq := Grammar.bill_proj (fun i => (L i).proj) (fun i => (u i).val)
  rw [show (fun i => (L i).proj.cfg (u i).val) = c from funext fun i => (u i).property] at eq
  unfold Grammar.bill at eq
  simp only [eq,CostGate.coeff,ite_mul,zero_mul]

namespace Grammar
lemma Budgeted.on_deck {L : ∀ i, Deck (b i) D} (h : Budgeted (fun i => (L i).full) G x j q N P)
    (c : ∀ i, (L i).Cfg (x i)) (hc : G.Accept j (bill c))
    (hw : ∏ i, (L i).weight (c i) ≠ 0) : volume q c ≤ N := by
  choose u hu using fun i => (L i).lift_weight (Finset.prod_ne_zero_iff.mp hw i (Finset.mem_univ i))
  rw [← funext hu,bill_proj] at hc
  rw [← funext hu,volume_proj]
  exact (h u hc).1
end Grammar

end SumProductProof

end

