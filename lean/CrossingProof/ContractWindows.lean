import CrossingProof.WiringSignals

/- Chapter 8. §8.4. For each fixed wiring, the signed contraction is the sum of products of open tables. Exterior data retain both ordered messages. -/
set_option autoImplicit false
set_option maxHeartbeats 1120000
noncomputable section
open Classical
namespace SumProductProof.Window

open Function Map
variable {I K : Type} {b : ℕ} {k : I → ℕ} (w : ∀ i, Window b (k i))

variable [Fintype I] {φ : Stubs k → Stubs k} (inv : Involutive φ)
    {l : ℕ}
lemma factor (r : Vert w → LocalRule) (h : ∀ v, (r v).Small l) :
    (∑ᶠ s : (v : Vert w) → (r v).state,
      if (glue w φ inv).Match (LocalRule.messages r s) then ∏ᶠ v, (r v).wt (s v) else 0)
      = ∑ y : Boundary φ l, ∏ i, (w i).part (fun v => r ⟨i,v⟩) (y.get i) := by
  let _ (i : I) := Fintype.ofFinite (w i).V
  let _ (v : Vert w) := Fintype.ofFinite (r v).state
  have small (s : ∀ v, (r v).state) (d) :
      (LocalRule.messages r s d).1 < 2^l ∧ (LocalRule.messages r s d).2 < 2^l :=
    ⟨(h d.1).fst _ _,(h d.1).snd _ _⟩
  rw [finsum_eq_sum_of_fintype]
  simp_rw [fun s => match_filter w inv _ (small s)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [part,Map.partition_eq]
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (Equiv.piCurry fun i v => (r ⟨i,v⟩).state)
  intro s
  rw [finprod_eq_prod_of_fintype,Fintype.prod_sigma,Fintype.prod_ite_zero]
  congr!

lemma deck_factor {D : Type} (L : Deck b D)
    {x : Fin b → Bool} (c : L.Cfg x) {f : Vert w → L.R}
    (hf : Multiset.tab f = c.rows) (hm : (glue w φ inv).Match (onPorts L.sock f))
    (h : ∀ v, (L.rule (f v)).Small l) :
    L.weight c = ∑ y : Boundary φ l, ∏ i, (w i).part (fun v => L.rule (f ⟨i,v⟩)) (y.get i) :=
  (L.weight_eq c hf hm).trans (factor w inv _ h)

end SumProductProof.Window

end

