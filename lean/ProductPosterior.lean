import LocalRefinement
import MixedIterations

/- Reduction from small mixed sum and product to one uniform posterior partition. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ProductPosterior
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
open RectanglePartitions ComparisonEngine RetainedEntropy LocalSumProduct
open FiniteScales (Val)
open LocalRefinement SeparateHistories TailPosterior
open scoped Pointwise

variable {I J K Λ F : Type} [Field F]
variable {a : I → F} {c : J → F} {b : K → F}
variable {d n M : ℕ} {δ L D τ ρ : ℝ}

structure Data (s : Finset Ω) (p : Ω → A) (Z : Ω → F) (σ : Λ → F →+* ℂ)
    (n M : ℕ) (D τ ρ cutoff : ℝ) : Prop where
  nz : ∀ i ∈ s, Z i ≠ 0
  inj : det s (pair p Z) id
  arch : det s p (profile σ Z)
  positive : 0 < vol s p
  size : ∀ i ∈ s, co s p i = 1 ∨ cutoff ≤ Real.log (co s p i)
  localInfo : ∀ v : Val F, Addresses s p Z v n M ρ ∧
    ∃ R : ℕ, Variation s p (fun i => ord v (Z i)) D τ R

def fstVal (J : Type) (a : I → F) (x : I × J) := a x.1
def sndVal (I : Type) (c : J → F) (x : I × J) := c x.2

lemma add_inj (ha : Function.Injective a) (hb : Function.Injective b)
    (hc : Function.Injective c) (s : Finset ((I × J) × K)) :
    det s (pair (addObs (fstVal J a) (sndVal I c) b) (side (fstVal J a))) id := by
  intro i _ j _ he
  have hx : a i.1.1 = a j.1.1 := (Prod.mk.inj he).2
  have hz : c i.1.2 = c j.1.2 := (Prod.mk.inj (Prod.mk.inj he).1).2
  have hy : a i.1.1 + b i.2 = a j.1.1 + b j.2 := (Prod.mk.inj (Prod.mk.inj he).1).1
  rw [hx] at hy
  exact Prod.ext (Prod.ext (ha hx) (hc hz)) (hb (add_left_cancel hy))

lemma mul_inj {s : Finset ((I × J) × K)} {q : ((I × J) × K) → A}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hc : Function.Injective c) (hz : ∀ j, c j ≠ 0)
    (hd : det s q (mulObs (fstVal J a) (sndVal I c) b)) :
    det s (pair q (fun i => c i.1.2)) id := by
  intro i hi j hj he
  have h := hd i hi j hj (Prod.mk.inj he).1
  have hx : a i.1.1 * c i.1.2 = a j.1.1 * c j.1.2 := (Prod.mk.inj h).1
  have hz' : c i.1.2 = c j.1.2 := (Prod.mk.inj he).2
  rw [hz'] at hx
  exact Prod.ext (Prod.ext (ha (mul_right_cancel₀ (hz _) hx)) (hc hz')) (hb (Prod.mk.inj h).2)

lemma positive_vol {u w : Ω → C} {q : Ω → B}
    (he : 0 < allowance δ) (hL : 0 < L) (hs : s.Nonempty)
    (hu : Real.log s.card ≤ 3*L)
    (hp : 50 * allowance δ * s.card * L ≤ vol s p)
    (hm : vol s p - s.card * (allowance δ * L) -
      allowance δ * (ent s u + ent s w) ≤ vol s q) : 0 < vol s q := by
  have ha : (0:ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have h : ent s u + ent s w ≤ 6*s.card*L := by
    linarith [marginal_le s u,marginal_le s w,mul_le_mul_of_nonneg_left hu ha.le]
  have h' : 0 < allowance δ * s.card * L := by positivity
  linarith [mul_le_mul_of_nonneg_left h he.le]

variable [Fintype I] [Fintype J] [Fintype K] [Fintype Λ]
variable {c₀ : ℝ} {K₀ : ℕ → ℕ}

theorem posterior (h : Setup δ L c₀ ρ K₀ (2*n+4) d) (param : Parameters (allowance δ))
    (σ : Λ → F →+* ℂ) (hd : Fintype.card Λ ≤ d)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hc : Function.Injective c) (hx : ∀ i, a i ≠ 0) (hz : ∀ j, c j ≠ 0)
    (hu : (univ : Finset ((I × J) × K)).Nonempty)
    (hs : Scarcity univ (side (fstVal J a)) (addObs (fstVal J a) (sndVal I c) b)
      (mulObs (fstVal J a) (sndVal I c) b) δ L) :
    ∃ (A : Type) (p : ((I × J) × K) → A), Data univ p (fun i => c i.1.2) σ n
      (finiteCap K₀ n) (bound param) (tolerance param) ρ (allowance δ * L) := by
  obtain ⟨q,hw,harch,hv,hl⟩ := initial (z := sndVal I c) h (fun i => hz i.2) σ hd hs
  have hi := mul_inj ha hb hc hz hw
  obtain ⟨p,href,hsize,hcost,hvar⟩ := product_scale param a c q hi (fun i hi j hj eq => (Prod.mk.inj (hw i hi j hj eq)).1)
    (mul_nonneg h.ep.le hs.height.le)
  have hi' : det univ (pair p (fun i => c i.1.2)) id :=
    (pair_det (first_det.trans href) second_det).trans hi
  refine ⟨_,p,fun i _ => hz _,hi',href.trans harch,?_,fun i _ => hsize i,?_⟩
  · rw [injective_info _ _ _ hi,injective_info _ _ _ hi',← card_univ] at hcost
    exact positive_vol h.ep hs.height hu hs.size hv hcost
  intro v
  exact ⟨(hl v).refine href, hvar (ord v) (fun i j => ord_mul v _ _ (hx i) (hz j))⟩

lemma gap {N : ℕ} (hN : 1 < N) (hs : s.Nonempty)
    (g : Ω → A) (V : Finset A) (hg : ∀ i ∈ s, g i ∈ V)
    (hv : (V.card:ℝ) ≤ s.card * (N:ℝ)^(-δ)) :
    δ*Real.log N ≤ Real.log s.card - Real.log (s.image g).card := by
  have hp : (0:ℝ) < (s.image g).card := Nat.cast_pos.mpr (card_pos.mpr (hs.image g))
  have hq : (0:ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hN
  have h1 := (Nat.cast_le.mpr (card_le_card (image_subset_iff.mpr hg)) :
    ((s.image g).card:ℝ) ≤ V.card)
  have h2 := Real.log_le_log hp (h1.trans hv)
  rw [Real.log_mul hq.ne' (Real.rpow_pos_of_pos hn _).ne',Real.log_rpow hn] at h2
  linarith

lemma log_bound {N : ℕ} (_hN : 1 < N) (hs : s.Nonempty)
    (h : s.card ≤ N^3) : Real.log s.card ≤ 3 * Real.log N := by
  have h1 := Real.log_le_log (show (0:ℝ) < s.card from
    Nat.cast_pos.mpr (card_pos.mpr hs)) (Nat.cast_le.mpr h)
  simpa only [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] using h1

variable {S T U : Finset F} {N : ℕ}

abbrev Space (S T U : Finset F) := ((↥S × ↥U) × ↥T)
abbrev left (S : Finset F) := (Subtype.val : ↥S → F)

omit [Field F] in
lemma population (hS : S.Nonempty) (hT : T.Nonempty) (hU : U.Nonempty) :
    (univ : Finset (Space S T U)).Nonempty := by
  obtain ⟨i,hi⟩ := hS
  obtain ⟨j,hj⟩ := hT
  obtain ⟨k,hk⟩ := hU
  exact ⟨((⟨i,hi⟩,⟨k,hk⟩),⟨j,hj⟩),mem_univ _⟩

lemma scarcity_of_failure (hδ : 0 < δ) (hδ' : δ ≤ 1) (hN : 1 < N)
    (hS : S.Nonempty) (hT : T.Nonempty) (hU : U.Nonempty)
    (sS : S.card ≤ N) (sT : T.card ≤ N) (sU : U.card ≤ N)
    (ha : ((S+T).card:ℝ) ≤ (S.card*T.card:ℝ) * (N:ℝ)^(-δ))
    (hm : ((S*U).card:ℝ) ≤ (S.card*U.card:ℝ) * (N:ℝ)^(-δ)) :
    Scarcity univ (side (fstVal ↥U (left S)))
      (addObs (fstVal ↥U (left S)) (sndVal ↥S (left U)) (left T))
      (mulObs (fstVal ↥U (left S)) (sndVal ↥S (left U)) (left T)) δ (Real.log N) := by
  have hn := population hS hT hU
  have hinj := add_inj (show Function.Injective (left S) from Subtype.val_injective)
    (show Function.Injective (left T) from Subtype.val_injective)
    (show Function.Injective (left U) from Subtype.val_injective) univ
  refine ⟨hδ,hδ',Real.log_pos (by exact_mod_cast hN),log_bound hN hn ?_,?_,?_⟩
  · simp only [card_univ,Fintype.card_prod,Fintype.card_coe]
    rw [show N^3 = N*N*N by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul sS sU) sT
  · rw [injective_info _ _ _ hinj]
    apply le_trans _ (vol_lower _ _)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply gap hN hn _ ((S+T) ×ˢ U)
    · exact fun i _ => mem_product.mpr
        ⟨mem_add.mpr ⟨_,i.1.1.property,_,i.2.property,rfl⟩,i.1.2.property⟩
    · simp only [card_product,Space,card_univ,Fintype.card_prod,Fintype.card_coe,Nat.cast_mul]
      apply (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans
      exact le_of_eq (by ring)
  · apply gap hN hn _ ((S*U) ×ˢ T)
    · exact fun i _ => mem_product.mpr
        ⟨mem_mul.mpr ⟨_,i.1.1.property,_,i.1.2.property,rfl⟩,i.2.property⟩
    · simp only [card_product,Space,card_univ,Fintype.card_prod,Fintype.card_coe,Nat.cast_mul]
      apply (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)).trans
      exact le_of_eq (by ring)

/-- This implication uses only elementary field operations and the given family of embeddings. -/
theorem from_failure (h : Setup δ (Real.log N) c₀ ρ K₀ (2*n+4) d)
    (param : Parameters (allowance δ)) (σ : Λ → F →+* ℂ) (hd : Fintype.card Λ ≤ d)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hN : 1 < N)
    (hS : S.Nonempty) (hT : T.Nonempty) (hU : U.Nonempty)
    (nS : (0:F) ∉ S) (nU : (0:F) ∉ U)
    (sS : S.card ≤ N) (sT : T.card ≤ N) (sU : U.card ≤ N)
    (ha : ((S+T).card:ℝ) ≤ (S.card*T.card:ℝ) * (N:ℝ)^(-δ))
    (hm : ((S*U).card:ℝ) ≤ (S.card*U.card:ℝ) * (N:ℝ)^(-δ)) :
    ∃ (A : Type) (p : Space S T U → A),
      Data univ p (fun i => left U i.1.2) σ n (finiteCap K₀ n)
        (bound param) (tolerance param) ρ (allowance δ * Real.log N) := by
  have hx : ∀ i, left S i ≠ (0:F) := fun i he => nS (by rw [← he]; exact i.property)
  have hz : ∀ i, left U i ≠ (0:F) := fun i he => nU (by rw [← he]; exact i.property)
  exact posterior h param σ hd (a := left S) (b := left T) (c := left U)
    Subtype.val_injective Subtype.val_injective Subtype.val_injective hx hz
    (population hS hT hU) (scarcity_of_failure hδ hδ' hN hS hT hU sS sT sU ha hm)

end
end ProductPosterior
