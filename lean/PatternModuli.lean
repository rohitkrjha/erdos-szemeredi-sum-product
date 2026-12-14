import IntegralContacts
import ModularProjection

/- Combining the congruences from many rows. An integer modulus is assigned to each pattern of successful contacts. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace PatternModuli
noncomputable section
open Classical Finset NumberField IsDedekindDomain ResidueSupport LocalSumProduct
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {E : Finset F} {x y : F}
variable {d n M : ℕ} {C θ W : ℝ} {v : Place F} {S U : Finset (Place F)}
variable {r : Place F → ℕ} {R : Place F → Finset F}
open IntegerDivisors IntegralContacts ModularProjection

variable {I J : Type} [Fintype I] [Fintype J] {P : Place F → Finset F}

def covered (A : I → Finset (Place F)) (v : Place F) :=
  univ.filter fun i => v ∉ A i

def many (U : Finset (Place F)) (A : I → Finset (Place F)) :=
  U.filter fun v => Fintype.card I ≤ 2*(covered A v).card

lemma weighted_miss {A : Finset (Place F)} (ha : A ⊆ U) (r : Place F → ℕ) :
    ∑ v ∈ U, (if v ∈ A then WeightedPlaces.weight logSize r v else 0) = wt A r := by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ha]
  rfl

lemma many_weight [Nonempty I] {A : I → Finset (Place F)}
    (hA : ∀ i, A i ⊆ U ∧ 8*wt (A i) r ≤ wt U r) :
    wt U r ≤ 2*wt (many U A) r := by
  let w := WeightedPlaces.weight logSize r
  let k := Fintype.card I
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr Fintype.card_pos
  let Q := fun (i : I) v => if v ∈ A i then w v else 0
  have h0 : ∀ v, 0 ≤ w v := fun v => mul_nonneg (logSize_pos v).le (Nat.cast_nonneg _)
  have hx : 8 * (∑ v ∈ U, ∑ i, Q i v) ≤ k * wt U r := by
    rw [sum_comm,mul_sum]
    change _ ≤ (Fintype.card I:ℝ)*wt U r
    rw [← card_univ,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i _
    unfold Q w
    rw [weighted_miss (hA i).1]
    exact (hA i).2
  let T := many U A
  have hy : k * wt U r ≤ k * wt T r + 2*(∑ v ∈ U, ∑ i, Q i v) := by
    change k * (∑ v ∈ U, w v) ≤ k * (∑ v ∈ T, w v) + _
    unfold T many
    rw [sum_filter,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro v _
    split
    · apply le_add_of_nonneg_right
      apply mul_nonneg (by norm_num)
      apply sum_nonneg
      intro i _
      exact ite_nonneg (h0 _) le_rfl
    next he =>
      let C := univ.filter (fun i => v ∈ A i)
      have hcount : C.card + (covered A v).card = k :=
        card_filter_add_card_filter_not (s := univ) (fun i => v ∈ A i) |>.trans card_univ
      have h' : (k:ℝ) ≤ 2*C.card := by
        exact_mod_cast (show k ≤ 2*C.card by unfold k at *; omega)
      have heq : ∑ i, Q i v = (C.card:ℝ)*w v := by
        unfold Q C
        rw [← sum_filter,sum_const,nsmul_eq_mul]
      rw [heq,mul_zero,zero_add,← mul_assoc]
      exact mul_le_mul_of_nonneg_right h' (h0 v)
  have hq := wt_nonneg U r
  change _ ≤ 2*wt T r
  apply le_of_mul_le_mul_left _ hk
  linarith only [hx,hy,mul_nonneg hk.le hq]

omit [NumberField F] in
lemma number_list (p : Finset F) (hp : p.card ≤ M) :
    ∃ t : Fin M → F, (∀ i, t i ∈ p ∨ t i = 0) ∧ ∀ z ∈ p, ∃ i, t i = z := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥p ≤ Fintype.card (Fin M) by simpa using hp)
  let t := Function.extend e (fun i => (i:F)) (fun _ => 0)
  have he : ∀ i, t (e i) = i.val := e.injective.extend_apply _ _
  refine ⟨t,?_,fun z hz => ⟨e ⟨z,hz⟩,he _⟩⟩
  intro i
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := hi
    exact Or.inl ((he j).symm ▸ j.property)
  exact Or.inr (Function.extend_apply' _ _ _ hi)

lemma whole_list (P : Place F → Finset F)
    (hs : ∀ v ∈ U, (P v).card ≤ M)
    (ht : ∀ v ∈ U, ∀ z ∈ P v, valAt v z ≤ 1) :
    ∃ t : Fin M → Fam F,
      (∀ j, Allowed U (t j)) ∧ ∀ v ∈ U, ∀ z ∈ P v, ∃ j, t j v = z := by
  have h : ∀ v, ∃ f : Fin M → F, v ∈ U →
      (∀ j, valAt v (f j) ≤ 1) ∧ ∀ z ∈ P v, ∃ j, f j = z := by
    intro v
    by_cases hv : v ∈ U
    · obtain ⟨f,hf,he⟩ := number_list _ (hs v hv)
      refine ⟨f,fun _ => ⟨?_,he⟩⟩
      intro i
      rcases hf i with hi|hi
      · exact ht v hv _ hi
      · rw [hi,map_zero]
        exact zero_le
    · exact ⟨fun _ => 0,fun hv' => (hv hv').elim⟩
  choose f hf using h
  exact ⟨fun j v => f v j,fun j v hv => (hf v hv).1 j,fun v hv => (hf v hv).2⟩

abbrev Pattern (I : Type) [Fintype I] (M : ℕ) :=
  {ν : I → Option (Fin M) // Fintype.card I ≤ 2*(univ.filter (fun i => ν i ≠ none)).card}

lemma allocation {A : I → Finset (Place F)} {Y : I → F} {t : Fin M → Fam F}
    {k : Place F → ℕ}
    (h : ∀ v ∈ U, ∀ i, v ∉ A i → ∃ j, Near (valAt v) (k v) (Y i) (t j v)) :
    ∃ T : Pattern I M → Finset (Place F), (∀ ν, T ν ⊆ U) ∧
      (∀ v ∈ many U A, ∃ ν, v ∈ T ν) ∧
      ∀ ν, ∀ i j, ν.val i = some j → ∀ v ∈ T ν, Near (valAt v) (k v) (Y i) (t j v) := by
  let T : Pattern I M → Finset (Place F) := fun ν => U.filter fun v =>
    ∀ i j, ν.val i = some j → Near (valAt v) (k v) (Y i) (t j v)
  refine ⟨T,fun _ => filter_subset _ _,?_,fun _ i j he _ hv => (mem_filter.mp hv).2 i j he⟩
  intro v hv
  obtain ⟨hv,hc⟩ := mem_filter.mp hv
  have ha : ∀ i, ∃ o : Option (Fin M), (v ∉ A i → o ≠ none) ∧
      ∀ j, o = some j → Near (valAt v) (k v) (Y i) (t j v) := by
    intro i
    by_cases hi : v ∈ A i
    · exact ⟨none,fun hn => (hn hi).elim,by simp⟩
    obtain ⟨j,hj⟩ := h v hv i hi
    exact ⟨some j,by simp,fun l he => by rw [← Option.some.inj he];exact hj⟩
  choose ν hν using ha
  have hsub : covered A v ⊆ univ.filter (fun i => ν i ≠ none) := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(hν i).1 (mem_filter.mp hi).2⟩
  exact ⟨⟨ν,hc.trans (Nat.mul_le_mul_left _ (card_le_card hsub))⟩,
    mem_filter.mpr ⟨hv,fun i => (hν i).2⟩⟩

structure Scheme (I J : Type) [Fintype I] [Fintype J] (M : ℕ)
    (a b : I → ℤ) (c : I → J → ℤ) (g : Pattern I M → ℕ)
    (w : Pattern I M → J → ℤ) (t : Pattern I M → Fin M → ℤ) : Prop where
  pos : ∀ ν, 0 < g ν
  left : ∀ ν j, 0 ≤ w ν j ∧ w ν j < g ν
  right : ∀ ν j, 0 ≤ t ν j ∧ t ν j < g ν
  congruence : ∀ ν i j, ν.val i = some j →
    (g ν:ℤ) ∣ a i + ∑ k, c i k * w ν k - b i * t ν j

lemma one_pattern {a b : I → ℤ} {c : I → J → ℤ} {u : J → F}
    {Y : I → F} {t : Fin M → Fam F}
    (hY : ∀ i, a i + ∑ j, (c i j:F) * u j = (b i:F) * Y i)
    (hu : ∀ j, IsIntegral ℤ (u j)) (ht : ∀ j, Allowed S (t j))
    (ν : Pattern I M)
    (he : ∀ i j, ν.val i = some j → ∀ v ∈ S, Near (valAt v) (r v) (Y i) (t j v)) :
    ∃ (w : J → ℤ) (t' : Fin M → ℤ), (∀ j, 0 ≤ w j ∧ w j < modulus S r) ∧
      (∀ j, 0 ≤ t' j ∧ t' j < modulus S r) ∧
      ∀ i j, ν.val i = some j →
        (modulus S r:ℤ) ∣ a i + ∑ k, c i k * w k - b i * t' j := by
  let z := fun j (_ : Place F) => u j
  obtain ⟨w,G,hw,hg,h⟩ := slopes S r z (fun j v _ =>
    v.valuation_le_one (K := F) (⟨u j,hu j⟩ : 𝓞 F))
  refine ⟨w,fun i => G (t i),hw,fun _ => hg _,?_⟩
  intro i j hij
  apply h _ (ht j)
  intro v hv
  unfold z
  rw [hY i]
  exact mult_close (int_le_one _ _) (he i j hij v hv)

/-- The strength involves the least common multiple. It does not require a choice
of places over rational primes or pairwise coprimality of preliminary moduli. -/
theorem make_scheme [Nonempty I] {a b : I → ℤ} {c : I → J → ℤ} {u : J → F}
    {Y : I → F} (hY : ∀ i, a i + ∑ j, (c i j:F)*u j = (b i:F) * Y i)
    (hu : ∀ j, IsIntegral ℤ (u j)) (hd : Module.finrank ℚ F ≤ d)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hW : θ*W ≤ wt U r) (hW' : wt U r ≤ W)
    (hs : ∀ v ∈ U, (P v).card ≤ M)
    (ht : ∀ v ∈ U, ∀ z ∈ P v, valAt v z ≤ 1)
    (h : ∀ i, Contact U r 1 n θ (Y i) P) :
    ∃ g w t, Scheme I J M a b c g w t ∧
      (∀ ν, Real.log (g ν) ≤ n * W) ∧
      n * θ^2 * W ≤ 2*d * Real.log (univ.lcm g : ℕ) := by
  obtain ⟨t,ht0,ht1⟩ := whole_list _ hs ht
  choose A hA using h
  have hA' : ∀ i, A i ⊆ U ∧ 8 * wt (A i) r ≤ wt U r :=
    fun i => ⟨(hA i).1,by simpa using (hA i).2.1⟩
  let k := depth r n θ
  have hC : ∀ v ∈ U, ∀ i, v ∉ A i → ∃ j, Near (valAt v) (k v) (Y i) (t j v) := by
    intro v hv i hi
    obtain ⟨z,hz,he⟩ := (hA i).2.2 v hv hi
    obtain ⟨j,he'⟩ := ht1 v hv z hz
    exact ⟨j,by rw [he'];exact he⟩
  obtain ⟨T,hT,hcov,hpattern⟩ := allocation hC
  let g := fun ν => modulus (T ν) k
  choose w t' hh using fun ν => one_pattern hY hu
    (fun j v hv => ht0 j v (hT ν hv)) ν (hpattern ν)
  have hg : ∀ ν, 0 < g ν := fun ν => modulus_pos _ _
  refine ⟨g,w,t',⟨hg,fun ν => (hh ν).1,fun ν => (hh ν).2.1,fun ν => (hh ν).2.2⟩,?_,?_⟩
  · intro ν
    exact (log_modulus _ _).trans ((upper_depth hθ' n (T ν) r).trans
      (mul_le_mul_of_nonneg_left ((wt_monotone (hT ν) r).trans hW') (Nat.cast_nonneg _)))
  · have hm : 0 < univ.lcm g := Nat.pos_of_ne_zero
      (lcm_ne_zero_iff.mpr (fun ν _ => (hg ν).ne'))
    have hn := overall T hcov k hd hm (fun ν => dvd_lcm (mem_univ ν))
    have he := (lower_depth (many U A) r n θ).trans hn
    have hw := hW.trans (many_weight hA')
    linarith only [he,mul_le_mul_of_nonneg_left hw
      (show (0:ℝ) ≤ n*θ by positivity)]

end
end PatternModuli
