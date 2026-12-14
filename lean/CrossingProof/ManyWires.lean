import CrossingProof.WireCodes

/- Chapter 8. §8.2. Lay down finitely many encoded comparisons and total their incidence exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

open Crossing
variable {X : Space} {N i j w : ℕ} {u v : X.el → Signal}
variable {I : Type}

lemma Web.links (W : Web N X) (D : Finset I) (p q : I → ℕ) (a b : I → X.el → Signal)
    (hp : ∀ i ∈ D, p i < N) (hq : ∀ i ∈ D, q i < N)
    (ha : ∀ i ∈ D, Local (p i) (a i)) (hb : ∀ i ∈ D, Local (q i) (b i))
    (hc : ∀ i ∈ D, Alphabet (a i) w) :
    ∃ (Z : Web N X) (A : X.el → Prop), Stable A ∧
      (∀ x, Z.Ok x ∧ A x ↔ W.Ok x ∧ ∀ i ∈ D, a i x = b i x) ∧
      ∀ z, Z.cost (inc z) =
        W.cost (inc z) + w * ∑ i ∈ D, (hit z (p i) + hit z (q i)) := by
  induction D using Finset.induction_on with
  | empty => exact ⟨W,fun _ => True,by intro _ _ _ _ _;trivial,by simp,by simp⟩
  | @insert r D hr ih =>
    have m : ∀ i ∈ D, i ∈ insert r D := fun _ => Finset.mem_insert_of_mem
    have e := Finset.mem_insert_self r D
    obtain ⟨Z,A,k,l,g⟩ := ih (fun i h => hp _ (m i h)) (fun i h => hq _ (m i h))
      (fun i h => ha _ (m i h)) (fun i h => hb _ (m i h)) (fun i h => hc _ (m i h))
    obtain ⟨V,B,t,c,s⟩ := Z.link (hp _ e) (hq _ e) (ha _ e) (hb _ e) (hc _ e)
    refine ⟨V,_,t.and k,fun x => ?_,fun z => ?_⟩
    · rw [← and_assoc,c,Finset.forall_mem_insert]
      have := l x
      tauto
    simp only [s,g,Finset.sum_insert hr,mul_add]
    ac_rfl

lemma few_hits {f : I → Dart ℕ} (h : Function.Injective f) (D : Finset I) (p : ℕ) :
    ∑ i ∈ D, hit p (f i).1 ≤ 4 := by
  let T := D.filter fun x => p = (f x).1
  have g : Function.Injective (fun x : ↥T => (f x).2) := by
    intro x y eq
    have a := (Finset.mem_filter.mp x.property).2
    have b := (Finset.mem_filter.mp y.property).2
    exact Subtype.ext (h (Prod.ext (a.symm.trans b) eq))
  have z := Fintype.card_le_of_injective _ g
  rw [Fintype.card_coe,Fintype.card_fin] at z
  unfold hit
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact z

end SumProductProof.Patch

end

