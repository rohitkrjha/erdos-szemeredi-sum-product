import CrossingProof.LoopTests

/- Chapter 8. §8.2. Put s ports and the vertices at distinct polygon sites. The internal assignments are the original vertex states. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

variable {V : Type} [Finite V] {s w K : ℕ}

lemma leg_bound (h : Nat.card V ≤ K) {leg : Fin s → Dart V} (k : Function.Injective leg) :
    s ≤ 4*K := by
  have b := Nat.card_le_card_of_injective leg k
  rw [Nat.card_prod,Nat.card_fin,Nat.card_fin] at b
  omega

lemma initial (h : Nat.card V ≤ K) (G : Map V) (r : V → LocalRule)
    (hr : ∀ v, (r v).Small w) (leg : Fin s → Dart V) (hi : Function.Injective leg)
    (hf : ∀ i, G.flip (leg i) = leg i) :
    ∃ P : Polygon (5*K+3) w s, P.Small K ∧
      ∀ x, P.eval x = G.partition r leg (encode x) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (∀ v, (r v).state)
  have hs := leg_bound h hi
  let pos (v : V) := s + (Fintype.equivFin V v).val
  have ip : Function.Injective pos := fun _ _ e =>
    (Fintype.equivFin V).injective (Fin.ext (Nat.add_left_cancel e))
  have bound (v : V) : pos v < 5*K+3 := by
    have a := (Fintype.equivFin V v).isLt
    have hv : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
    unfold pos
    omega
  let Y := Space.family pos (fun v => (r v).state)
  let X := Joint w s Y
  let m (d : Dart V) (x : X.el) := (r d.1).msg (x.2 d.1) d.2
  let b (i : Fin s) (x : X.el) := send (x.1 i)
  have la (v : V) : Local (pos v) (fun x : X.el => x.2 v) := fun _ _ _ => rfl
  have lm (d : Dart V) : Local (pos d.1) (m d) := (la _).post (fun y => (r d.1).msg y d.2)
  have lb (i : Fin s) : Local i.val (b i) := by
    have a : Local i.val (fun x : X.el => x.1 i) := fun _ _ _ => rfl
    exact a.post send
  have c (d : Dart V) : Alphabet (m d) w := by
    let _ := Fintype.ofFinite (r d.1).state
    let z (y) := (r d.1).msg y d.2
    refine ⟨Finset.univ.image z,Finset.card_image_le.trans ?_,fun x =>
      Finset.mem_image_of_mem z (Finset.mem_univ (x.2 d.1))⟩
    rw [Finset.card_univ,Fintype.card_eq_nat_card]
    exact (hr d.1).card
  obtain ⟨W,A,t,k,g⟩ := wireframe G pos leg ip (fun _ => Nat.le_add_right ..) bound hi hf
    (by omega) m lm c b lb
  let f (x : X.el) := ∏ v, (r v).wt (x.2 v)
  have sep : Separable f := by
    intro S x y
    unfold f
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => ((la v).post (r v).wt).separable S x y
  let P : Polygon (5*K+3) w s := ⟨Y,W,fun x => if A x then f x else 0,
    fun S => (sep S).mask A (t S)⟩
  refine ⟨P,⟨?_,?_,g⟩,fun x => ?_⟩
  · rw [Fintype.card_eq_nat_card]
    apply (LocalRule.card_states hr).trans
    rw [mul_comm K w]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w h)
  · intro x
    change |if A x then f x else 0| ≤ _
    split
    · exact (LocalRule.abs_prod_wt hr x.2).trans (one_le_pow₀ (by decide))
    rw [abs_zero]
    positivity
  rw [G.partition_eq]
  change (∑ y : Y.el, if W.Ok (x,y) then (if A (x,y) then f (x,y) else 0) else 0) = _
  apply Finset.sum_congr rfl
  intro y _
  rw [← ite_and]
  exact if_congr (k (x,y)) rfl rfl

end SumProductProof.Patch

end

