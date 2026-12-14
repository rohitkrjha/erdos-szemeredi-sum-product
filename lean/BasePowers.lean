import WeightedFactors
import OrdinaryPieces

/- Separate the large base powers of a Witt polynomial from its remaining slots. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace BasePowers
noncomputable section
open Classical Finset MvPolynomial SignedWeights NestedBounds
open PivotEnergy JetBounds IntegralExpressions TwoTranslations OrdinaryPieces
open SlotCounts (Slot Expn)
open Finsupp (weight)

variable {α K : Type} [Field K] {p s n a b d e r t E J : ℕ} [Fact p.Prime]
variable {H : Pair α s K} {G : ZPoly α}

def ordinary (s : ℕ) (K : Type) [Field K] : ZPoly α →+* Pair α s K :=
  MvPolynomial.map (Int.castRingHom _)

def fromBase (p s : ℕ) (K : Type) [Field K] : ZPoly α →+* Scalar α s K :=
  evalZ (powerVar p s)

omit [Fact p.Prime] in
lemma ordinary_coeff (G : ZPoly α) (i : α →₀ ℕ) :
    (ordinary s K G).coeff i = ↑(G.coeff i) := by rw [ordinary,coeff_map]; rfl

omit [Fact p.Prime] in
lemma ordinary_z (G : ZPoly α) : Zdeg p 0 (ordinary s K G) := by
  intro i
  rw [ordinary_coeff,const_weight,zero_mul,sub_zero,Nat.cast_zero,
    ← map_intCast (C : K →+* Scalar α s K)]
  exact Bound.const _ _

lemma map_degree {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (F : MvPolynomial α R) :
    (MvPolynomial.map φ F).totalDegree ≤ F.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

lemma ordinary_t (G : ZPoly α) : (ordinary s K G).totalDegree ≤ G.totalDegree := map_degree _ _

lemma ordinary_X (i : α) : ordinary s K (X i) = X i := map_X _ _

omit [Fact p.Prime] in
lemma fromBase_X (i : α) : fromBase p s K (X i) = powerVar p s i := eval₂Hom_X' _ _ _

lemma fromBase_power [CharP K p] (G : ZPoly α) :
    fromBase p s K G = (readW p s K G).coeff 0 ^ (p^s) := by
  rw [base_read,← iterateFrobenius_def,map_evalZ]
  rfl

theorem by_degree {p : ZPoly α} {P : MvPolynomial α ℤ → ℕ → Prop}
    (atoms : ∀ c d, P (C c) d)
    (add : ∀ f g d, P f d → P g d → P (f+g) d)
    (step : ∀ f i d, f.totalDegree ≤ d → P f d → P (f*X i) (d+1))
    (hp : p.totalDegree ≤ d) : P p d := by
  have mono : ∀ (u : α →₀ ℕ) (a : ℤ), ∀ d, (monomial u a).totalDegree ≤ d →
      P (monomial u a) d := by
    apply induction_on_monomial (motive := fun f => ∀ d, f.totalDegree ≤ d → P f d)
    · exact fun a d _ => atoms a d
    intro q i ih t hq
    by_cases hz : q = 0
    · rw [hz,zero_mul]
      simpa only [map_zero] using atoms 0 t
    rw [totalDegree_mul_of_isDomain hz (X_ne_zero _),totalDegree_X] at hq
    cases t with
    | zero => omega
    | succ t => exact step _ _ _ (by omega) (ih _ (by omega))
  rw [← support_sum_monomial_coeff p]
  suffices h : ∀ s ⊆ p.support, P (∑ v ∈ s, monomial v (p.coeff v)) d from h _ Subset.rfl
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simpa using atoms 0 d
  | @insert a s ha ih =>
    intro hs
    rw [sum_insert ha]
    obtain ⟨ha',hs'⟩ := insert_subset_iff.mp hs
    exact add _ _ _ (mono _ _ _ (by
      rw [totalDegree_monomial _ (mem_support_iff.mp ha')]
      exact (le_totalDegree ha').trans hp)) (ih hs')

variable [CharP K p]

lemma remainder_piece (h : G.totalDegree ≤ d) :
    Pieces p H 0 d 1 (C (fromBase p s K G) - ordinary s K G) := by
  refine by_degree (P := fun g n => Pieces p H 0 n 1 (C (fromBase p s K g) - ordinary s K g))
    ?_ ?_ ?_ h
  · intro a n
    rw [fromBase,evalZ,eval₂Hom_C,ordinary,map_C,sub_self]
    exact Pieces.zero
  · intro f g n hf hg
    rw [map_add,map_add,map_add,add_sub_add_comm]
    exact hf.add hg
  intro f i n hf ih
  have hh : Pieces p H 0 n 0 (ordinary s K f) := static (ordinary_z _) ((ordinary_t _).trans hf)
  rw [map_mul,map_mul,map_mul,fromBase_X,ordinary_X]
  have h0 := (ih.mul (power_piece i)).add (hh.mul (gap_piece i))
  rw [show C (fromBase p s K f) * C (powerVar p s i) - ordinary s K f * X i =
    (C (fromBase p s K f)-ordinary s K f)*C (powerVar p s i)+ordinary s K f*gap p s i by
      rw [gap]; ring]
  exact h0

lemma modulus_piece (G : ZPoly α) :
    Pieces p (ordinary s K G) 0 G.totalDegree 1 (C (fromBase p s K G)) := by
  have h := (remainder_piece (G := G) (H := ordinary s K G) (p := p) le_rfl).add
    (Pieces.base (ordinary_t _))
  rwa [sub_add_cancel] at h

variable [Fintype α]

def quotient (p : ℕ) (x : Expn α s) (i : α) := x (i,0) / p^s
def leftover (p : ℕ) (x : Expn α s) : Expn α s :=
  MonomialGrid.fill x (fun i => x (i,0) % p^s)

omit [CharP K p] in
lemma quotient_le (x : Expn α s) (h : weight (SlotCounts.wt p) x ≤ d*p^s) :
    ∑ i, quotient p x i ≤ d := by
  have hp := pow_pos (Fact.out : Nat.Prime p).pos s
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [sum_mul]
  apply le_trans _ h
  rw [MonomialGrid.weight_formula]
  exact sum_le_sum fun i _ => (Nat.div_mul_le_self _ _).trans (Nat.le_add_right _ _)

omit [CharP K p] in
lemma leftover_le (x : Expn α s) (h : weight (SlotCounts.energy p) x ≤ e) :
    weight (SlotCounts.wt p) (leftover p x) ≤ e+Fintype.card α*p^s := by
  have hp := pow_pos (Fact.out : Nat.Prime p).pos s
  rw [leftover,MonomialGrid.weight_formula]
  apply le_trans _ (Nat.add_le_add_right h _)
  rw [MonomialGrid.energy_formula,← card_univ,← smul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [MonomialGrid.fill_z,MonomialGrid.fill_apply,Fin.val_zero,ite_eq_left rfl,add_comm]
  apply Nat.add_le_add _ (Nat.mod_lt _ hp).le
  rw [SlotCounts.Z,EnergySample.stat]
  apply sum_le_sum
  intro j _
  simp only [SlotCounts.step,SlotCounts.energy,SlotCounts.wt,SlotCounts.idx,Fin.val_succ]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

omit [Fact p.Prime] [CharP K p] in
lemma decompose (x : Expn α s) (a : K) :
    monomial x a = monomial (leftover p x) a *
      ∏ i : α, powerVar p s i ^ quotient p x i := by
  rw [monomial_eq,monomial_eq,Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp),Fintype.prod_prod_type,Fintype.prod_prod_type,
    mul_assoc,← prod_mul_distrib]
  apply congrArg (_ * ·)
  apply prod_congr rfl
  intro i _
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,mul_right_comm,powerVar,← pow_mul,← pow_add]
  simp [leftover,MonomialGrid.fill_apply,quotient,Nat.mod_add_div]

lemma of_small {Q : Scalar α s K}
    (h : Bound (deg p) ((d*p^s:ℕ):ℤ) Q) (h' : Bound (en p) e Q) :
    Pieces p H (e+Fintype.card α*p^s) d 0 (C Q) := by
  rw [← support_sum_monomial_coeff Q,map_sum]
  apply Pieces.sum
  intro x hx
  have hd := h _ hx
  have he := h' _ hx
  rw [w_deg] at hd
  rw [w_en] at he
  have hq := quotient_le (d := d) (p := p) x (by exact_mod_cast hd)
  have hl := leftover_le (e := e) (p := p) x (by exact_mod_cast he)
  rw [decompose (p := p),map_mul,map_prod]
  have hr : Pieces p H (e+Fintype.card α*p^s) 0 0 (C (monomial (leftover p x) (Q.coeff x))) := by
    refine static (Zdeg.scalar ((atom _ _ _).mono ?_)) (by rw [totalDegree_C])
    rw [w_deg]
    exact_mod_cast hl
  have ht : Pieces p H 0 (∑ i, quotient p x i) 0
      (∏ i, C (powerVar p s i ^ quotient p x i)) := by
    apply Pieces.prod
    intro i _
    rw [map_pow]
    simpa only [mul_zero,mul_one] using
      (power_piece (p := p) (H := H) i).pow (quotient p x i)
  exact (hr.mul ht).mono (by omega) (by omega) le_rfl

theorem separate {Φ : Scalar α s K} (h : Bound (deg p) ((d*p^s:ℕ):ℤ) Φ)
    (h' : Bound (en p) e Φ) (hg : G.totalDegree ≤ a)
    (hd : (readW p s K G).coeff 0 ^ ((E+J)*p^s) ∣ Φ) :
    ∃ B : Pair α s K, Zdeg p (e+Fintype.card α*p^s+J*p^s) B ∧
      B.totalDegree ≤ d+(E+J)*a ∧
      ∀ x, Near p x (J*p^s+1) (C Φ - ordinary s K G ^ E * B) := by
  rw [mul_comm, pow_mul,← fromBase_power] at hd
  obtain ⟨Q,hQ⟩ := hd
  by_cases hz : fromBase p s K G ^ (E+J) = 0
  · rw [hz,zero_mul] at hQ
    refine ⟨0,Zdeg.zero,by simp,fun x => ?_⟩
    rw [hQ,map_zero,mul_zero,sub_zero]
    exact Near.zero _ _ _
  rw [hQ] at h h'
  have ht := of_small (H := ordinary s K G)
    (WeightedFactors.factor (fun i => by simp [deg,WittGrading.place]) hz h)
    (WeightedFactors.factor (fun i => by simp [en,WittGrading.place]; positivity) hz h')
  have hb := ((modulus_piece (p := p) (s := s) (K := K) G).pow (E+J)).mul ht
  rw [mul_zero,zero_add,mul_one,add_zero,← map_pow,← map_mul,← hQ] at hb
  refine (hb.mono le_rfl ?_ le_rfl).extract (ordinary_z G)
  rw [add_comm d]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hg) _
end
end BasePowers
