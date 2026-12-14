import CrossingProof.Alphabet

/- Chapter 8. §8.2. Reject boundary messages outside the original alphabet, including when the replacement has larger width. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

variable {K M L H s : ℕ}
variable {V : Type} (w : ℕ) (r : V → LocalRule) (leg : Fin s → Dart V)

def Legal (x : Fin s → Signal) := ∀ i, Fits w (x i)

lemma as_boundary {x : Fin s → Signal} (h : Legal w x) :
    ∃ y : Bdy w s, x = encode y :=
  ⟨fun i => (⟨_,(h i).1⟩,⟨_,(h i).2⟩),rfl⟩

def Keeps (v : V) (a : (r v).state) : Prop :=
  ∀ i, (v,i) ∈ Set.range leg → Fits w ((r v).msg a i)

def mask (v : V) : LocalRule :=
  {r v with wt := fun a => if Keeps w r leg v a then (r v).wt a else 0}

lemma mask_small (v : V) {d : ℕ} (h : (r v).Small d) : (mask w r leg v).Small d := by
  refine ⟨h.card,h.fst,h.snd,fun a => ?_⟩
  dsimp [mask]
  split
  · exact h.wt _
  simp

lemma mask_id (h : ∀ v, (r v).Small w) : mask w r leg = r := by
  have all v a : Keeps w r leg v a := fun p _ => ⟨(h v).fst a p,(h v).snd a p⟩
  funext v
  simp [mask,all]

lemma check_ports [Finite V] (G : Map V) (x : Fin s → Signal) :
    G.partition (mask w r leg) leg x =
      if Legal w x then G.partition r leg x else 0 := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (∀ v, (r v).state)
  let weight (a : ∀ v, (r v).state) :=
    if G.Matched leg x (LocalRule.messages r a) then
      ∏ v, (mask w r leg v).wt (a v) else 0
  have rewrite : G.partition (mask w r leg) leg x = ∑ a, weight a := by
    simp only [Map.partition,finprod_eq_prod_of_fintype]
    change (∑ᶠ a, weight a) = _
    exact finsum_eq_sum_of_fintype _
  rw [rewrite]
  by_cases legal : Legal w x
  · rw [ite_eq_left legal,Map.partition_eq]
    apply Finset.sum_congr rfl
    intro a _
    unfold weight
    split
    next good =>
      apply Finset.prod_congr rfl
      intro v _
      apply ite_eq_left
      rintro p ⟨i,hi⟩
      change Fits w (LocalRule.messages r a (v,p))
      rw [← hi,good.leg]
      exact legal i
    rfl
  rw [ite_eq_right legal]
  obtain ⟨i,h⟩ := not_forall.mp legal
  apply Finset.sum_eq_zero
  intro a _
  unfold weight
  split
  next good =>
    apply Finset.prod_eq_zero (Finset.mem_univ (leg i).1)
    apply ite_eq_right
    intro g
    apply h
    rw [← good.leg]
    exact g (leg i).2 ⟨i,rfl⟩
  rfl

def Piece.filtered (p : Piece s) := {p with rule := mask w p.rule p.leg}

lemma Piece.Bounds.filtered {p : Piece s} (h : p.Bounds K M L H w) :
    (p.filtered w).Bounds K M L H w :=
  ⟨h.lower,h.upper,fun v => mask_small _ _ _ v (h.wide v),
    fun i j v => mask_small _ _ _ v (h.narrow i j v)⟩

end SumProductProof.Patch

end

