import SeparationCost

/- A horizontal bound for a product with a common quotient in
some positions and a separate quotient for each label in others.
The cost of the label list is charged only in the second estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
namespace HybridWords
noncomputable section
open Classical Finset SeparationCost
open Real (log)

variable {K X Y I J : Type} [Field K] [Fintype J] [DecidableEq J] [Fintype I]
  {A E G B : I → J → X → Y → K} {c d β : ℝ}

def work (J X : Type) [Fintype J] [Fintype X] : ℝ :=
  Fintype.card J * log (Fintype.card X)

lemma expand (u v : J → K) :
    (∏ j, (u j + v j)) = ∑ T : Finset J, ∏ j, if j ∈ T then u j else v j := by
  rw [Finset.prod_add, powerset_univ]
  refine sum_congr rfl fun t _ => ?_
  rw [Finset.prod_ite]
  simp [show (univ.filter fun j => j ∉ t) = univ \ t by ext;simp]

def letter (B E G : I → J → X → Y → K) (S T : Finset J)
    (i : I) (j : J) (x : X) (y : Y) :=
  if j ∈ T then (if j ∈ S then E i j x y else 0)
  else if j ∈ S then G i j x y else B i j x y

def full (B A : I → J → X → Y → K) (S : Finset J)
    (x : J → X) (y : I × (J → Y)) : K :=
  ∏ j, if j ∈ S then A y.1 j (x j) (y.2 j) else B y.1 j (x j) (y.2 j)

def pattern (B E G : I → J → X → Y → K) (S T : Finset J)
    (x : J → X) (y : I × (J → Y)) : K :=
  ∏ j, letter B E G S T y.1 j (x j) (y.2 j)

def tail (B A : I → J → X → Y → K) (β : ℝ) (x : J → X) (y : I × (J → Y)) : K :=
  ∑ S : Finset J, if β * Fintype.card J < (S.card:ℝ) then full B A S x y else 0

omit [Fintype I] in
lemma opened (h : ∀ i j x y, A i j x y = E i j x y + G i j x y) (S : Finset J)
    (x : J → X) (y : I × (J → Y)) : full B A S x y = ∑ T, pattern B E G S T x y := by
  let u (j : J) := if j ∈ S then E y.1 j (x j) (y.2 j) else 0
  let v (j : J) := if j ∈ S then G y.1 j (x j) (y.2 j) else B y.1 j (x j) (y.2 j)
  refine Eq.trans ?_ (expand u v)
  exact prod_congr rfl fun j _ => by by_cases hj : j ∈ S <;> simp [u,v,h,hj]

lemma bits (J : Type) [Fintype J] :
    log (Fintype.card (Finset J)) = Fintype.card J * log 2 := by
  rw [Fintype.card_finset,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]

lemma budget (S : Finset J) (a d : ℝ) :
    (∑ j, (a - if j ∈ S then d else 0)) = Fintype.card J * a - S.card * d := by
  rw [sum_sub_distrib,sum_ite_mem,univ_inter,sum_const,sum_const,card_univ,
    nsmul_eq_mul,nsmul_eq_mul]

variable [Fintype X]

omit [Fintype I] in
lemma first (he : ∀ j, Bound (log (Fintype.card X) - c)
    (fun x (y : I × Y) => E y.1 j x y.2))
    (B G : I → J → X → Y → K) (S T : Finset J) :
    Bound (work J X - (S ∩ T).card * c) (pattern B E G S T) := by
  unfold pattern work
  rw [← budget (S ∩ T)]
  let F (j : J) (x : J → X) (y : I × (J → Y)) := letter B E G S T y.1 j (x j) (y.2 j)
  apply SeparationCost.product (F:=F)
  intro j
  by_cases hj : j ∈ S ∩ T
  · rw [ite_eq_left hj]
    have hw := (he j).pull (fun x : J → X => x j) (fun y : I × (J → Y) => (y.1,y.2 j))
    simpa only [F,letter,ite_eq_left (mem_inter.mp hj).1,ite_eq_left (mem_inter.mp hj).2] using hw
  · rw [ite_eq_right hj,sub_zero]
    exact (Bound.fore (fun x (y : I × Y) => letter B E G S T y.1 j x y.2)).pull
      (fun x : J → X => x j) (fun y : I × (J → Y) => (y.1,y.2 j))

lemma second (hg : ∀ i j, Bound (log (Fintype.card X) - d) (G i j))
    (B E : I → J → X → Y → K) (S T : Finset J) :
    Bound (log (Fintype.card I) + (work J X - (S \ T).card * d))
      (pattern B E G S T) := by
  unfold work
  rw [← budget (S \ T)]
  let F (i : I) (x : J → X) (y : J → Y) := ∏ j, letter B E G S T i j (x j) (y j)
  apply SeparationCost.stack (F:=F)
  intro i
  apply SeparationCost.product
    (F:=fun j (x:J → X) (y:J → Y) => letter B E G S T i j (x j) (y j))
  intro j
  by_cases hj : j ∈ S \ T
  · rw [ite_eq_left hj]
    have hw := (hg i j).pull (fun x : J → X => x j) (fun y : J → Y => y j)
    simpa only [letter,ite_eq_left (mem_sdiff.mp hj).1,ite_eq_right (mem_sdiff.mp hj).2] using hw
  · rw [ite_eq_right hj,sub_zero]
    exact (Bound.fore (letter B E G S T i j)).pull (fun x : J → X => x j) (fun y : J → Y => y j)

theorem horizontal (B : I → J → X → Y → K)
    (h : ∀ i j x y, A i j x y = E i j x y + G i j x y)
    (he : ∀ j, Bound (log (Fintype.card X) - c)
      (fun x (y : I × Y) => E y.1 j x y.2))
    (hg : ∀ i j, Bound (log (Fintype.card X) - d) (G i j))
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hi : log (Fintype.card I) ≤ β * Fintype.card J * (d-c)/2) :
    Bound (work J X - Fintype.card J * (β*c/2 - 2*log 2)) (tail B A β) := by
  let w := work J X - β * Fintype.card J * c / 2
  have aux (S T : Finset J) (hs : β*Fintype.card J < (S.card:ℝ)) :
      Bound w (pattern B E G S T) := by
    by_cases h0 : β * Fintype.card J / 2 ≤ ((S ∩ T).card:ℝ)
    · exact (first he B G S T).mono (by
        unfold w; linarith only [mul_le_mul_of_nonneg_right h0 hc])
    · have h1 : β * Fintype.card J / 2 ≤ ((S \ T).card:ℝ) := by
        have hu : ((S ∩ T).card:ℝ) + (S \ T).card = S.card := by
          exact_mod_cast S.card_inter_add_card_sdiff T
        linarith only [hs,hu,h0]
      exact (second hg B E S T).mono (by
        unfold w; linarith only [hi,mul_le_mul_of_nonneg_right h1 hd])
  let V (S : Finset J) (x : J → X) (y : I × (J → Y)) :=
    if β*Fintype.card J < (S.card:ℝ) then full B A S x y else 0
  have hp (S : Finset J) : Bound (log (Fintype.card (Finset J)) + w) (V S) := by
    by_cases hs : β*Fintype.card J < (S.card:ℝ)
    · simp only [V,ite_eq_left hs,opened h]
      exact SeparationCost.total (F:=pattern B E G S) fun t => aux S t hs
    · simp only [V,ite_eq_right hs]
      exact
        (Bound.zero (X:=J → X) (Y:=I × (J → Y)) (K:=K) (log (Fintype.card (Finset J)) + w))
  exact (SeparationCost.total hp).mono (by rw [bits];unfold w; exact le_of_eq (by ring))

end
end HybridWords
