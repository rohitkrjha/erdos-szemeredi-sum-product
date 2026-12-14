import HybridWords

/- The second flattening keeps both list indices together.
We use the unsplit discrepancy, hence its cost in this direction
depends only on the two symbol alphabets. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
namespace SymbolCost
noncomputable section
open Classical Finset SeparationCost HybridWords Separate
open Real (log)

variable {K X Y I J D B V : Type} [Field K]
    [Fintype J] [DecidableEq J] [Fintype I]
    {A P : I → J → D × B → D × V → K} {a β : ℝ}

def cross (M : D × B → D × V → K) (z : B × V) (r : D × D) : K :=
  M (r.1,z.1) (r.2,z.2)

def pair (x : J → D) (u : J → B) := fun j => (x j,u j)

def upright (Q : (J → D × B) → I × (J → D × V) → K)
    (z : (J → B) × (J → V)) (r : I × (J → D) × (J → D)) : K :=
  Q (pair r.2.1 z.1) (r.1,pair r.2.2 z.2)

lemma vertical (hA : ∀ i j, Bound a (cross (A i j))) (hP : ∀ i j, Bound a (cross (P i j)))
    (β : ℝ) :
    Bound (log (Fintype.card I) + Fintype.card J * (a + log 2)) (upright (tail P A β)) := by
  let cost := Fintype.card J * a
  let term (i : I) (S : Finset J) (z : (J → B) × (J → V)) (r : (J → D) × (J → D)) :=
    if β * Fintype.card J < (S.card:ℝ) then upright (full P A S) z (i,r) else 0
  have hm (i : I) (S : Finset J) : Bound cost (term i S) := by
    by_cases h : β * Fintype.card J < (S.card:ℝ)
    · let F (j : J) (z : (J → B) × (J → V)) (r : (J → D) × (J → D)) :=
        cross (if j ∈ S then A i j else P i j) (z.1 j,z.2 j) (r.1 j,r.2 j)
      have hc (j : J) : Bound a (F j) := by
        have hd : Bound a (cross (if j ∈ S then A i j else P i j)) := by
          split
          · exact hA i j
          exact hP i j
        exact hd.pull (fun z : (J → B) × (J → V) => (z.1 j,z.2 j))
          (fun r : (J → D) × (J → D) => (r.1 j,r.2 j))
      have he : term i S = fun z r => ∏ j, F j z r := by
        funext z r
        simp only [term,ite_eq_left h,upright,full,pair]
        exact prod_congr rfl fun j _ => by by_cases hj : j ∈ S <;> simp [F,cross,hj]
      rw [he]
      simpa only [sum_const,card_univ,nsmul_eq_mul,cost] using
        SeparationCost.product (c:=fun _ => a) hc
    · simp only [term,ite_eq_right h]
      exact Bound.zero _
  have hb := SeparationCost.stack (fun i => SeparationCost.total (hm i))
  exact hb.mono (by rw [bits];unfold cost;apply le_of_eq;ring)

variable [Fintype X] [Fintype Y]

lemma symbol (R : D → D → K) (mask : D × D → X) (F : X → V → B → K) :
    SumOf (Fintype.card X) (fun z : B × V =>
      fun r : D × D => R r.2 r.1 * F (mask r) z.2 z.1) := by
  refine ⟨X,inferInstance,le_rfl,fun z x => F x z.2 z.1,
    fun r x => if x = mask r then R r.2 r.1 else 0,?_⟩
  intro z r
  simp [mul_comm]

lemma symbols (R : D → D → K) (u : D → X) (v : D → Y)
    (F : X → V → B → K) (G : Y → V → B → K) :
    let c := log (Fintype.card (X ⊕ Y))
    Bound c (cross (fun (l : D × B) (r : D × V) =>
        R r.1 l.1 * (F (u l.1) r.2 l.2 - G (v r.1) r.2 l.2))) ∧
    Bound c (cross (fun (l : D × B) (r : D × V) => R r.1 l.1 * G (v r.1) r.2 l.2)) := by
  have hx := symbol R (u ∘ Prod.fst) F
  have hy := symbol R (v ∘ Prod.snd) G
  refine ⟨⟨_,card_exp (X ⊕ Y),?_⟩,⟨_,card_exp (X ⊕ Y),?_⟩⟩
  · rw [Fintype.card_sum]
    change SumOf _ (fun z : B × V => fun r : D × D =>
      R r.2 r.1 * (F (u r.1) z.2 z.1 - G (v r.2) z.2 z.1))
    simp only [sub_eq_add_neg,mul_add,mul_neg]
    exact hx.plus hy.neg
  · exact hy.mono (by rw [Fintype.card_sum];omega)

end
end SymbolCost
