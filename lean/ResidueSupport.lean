import ProductPosterior
import WeightedPlaces

/- Extract a set of distinct bounded ratios with common lists of relative residue classes. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ResidueSupport
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
open ProductPosterior LocalSumProduct LocalRefinement
open FiniteScales (Val)
open WeightedPlaces
open NumberField IsDedekindDomain
open scoped NumberField

variable {F : Type} [Field F] [NumberField F]
variable {Z : Ω → F} {n M d : ℕ} {D τ ρ L θ α β C₀ : ℝ}

abbrev Place (F : Type) [Field F] [NumberField F] := HeightOneSpectrum (𝓞 F)
abbrev Emb (F : Type) [Field F] [NumberField F] := F →+* ℂ

def valAt (v : Place F) : Val F := v.valuation F
def logSize (v : Place F) := Real.log (Ideal.absNorm v.asIdeal)
def placeOrd (v : Place F) (x : F) : ℤ := ord (valAt v) x
def cost (S : Finset (Place F)) (x : F) :=
  ∑ v ∈ S, logSize v * ((placeOrd v x).natAbs : ℝ)
def wt (U : Finset (Place F)) (r : Place F → ℕ) :=
  total U (WeightedPlaces.weight logSize r)
def Close (v : Place F) (h : ℝ) (x : F) (R : Finset F) : Prop :=
  ∃ t ∈ R, ∃ g : ℤ, h ≤ (g:ℝ) ∧ Rel (valAt v) g x t

def exceptions (U : Finset (Place F)) (r : Place F → ℕ) (n : ℕ) (θ : ℝ)
    (x : F) (R : Place F → Finset F) :=
  U.filter (fun v => ¬ Close v (n*θ*r v) x (R v))

structure Lists (E : Finset F) (d n M : ℕ) (C₀ θ : ℝ)
    (S U : Finset (Place F)) (r : Place F → ℕ) (R : Place F → Finset F) : Prop where
  sub : U ⊆ S
  pos : ∀ v ∈ U, 0 < r v
  large : θ * wt S r ≤ wt U r
  nz : (0:F) ∉ E
  arch : ∀ x ∈ E, ∀ σ : F →+* ℂ, ‖σ x‖ ≤ 2
  units : ∀ x ∈ E, ∀ v ∉ S, placeOrd v x = 0
  height : ∀ x ∈ E, cost S x ≤ C₀ * wt S r
  centres : ∀ v ∈ U, (0:F) ∉ R v ∧ (R v).card ≤ M
  errors : ∀ x ∈ E, 16 * d * wt (exceptions U r n θ x R) r ≤ wt U r

lemma logSize_pos (v : Place F) : 0 < logSize v := by
  apply Real.log_pos
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

lemma logSize_lower (v : Place F) : Real.log 2 ≤ logSize v := by
  apply Real.log_le_log (by norm_num)
  exact_mod_cast (show 2 ≤ Ideal.absNorm v.asIdeal from
    NumberField.HeightOneSpectrum.one_lt_absNorm v)

lemma placeOrd_div (v : Place F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    placeOrd v (x/y) = placeOrd v x - placeOrd v y := by
  have he := ord_mul (valAt v) (x/y) y (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at he
  unfold placeOrd
  omega

lemma cost_ratio (S : Finset (Place F)) (hi : Z i ≠ 0) (hj : Z j ≠ 0) :
    cost S (Z j/Z i) = energy S logSize (fun v k => placeOrd v (Z k)) i j := by
  apply sum_congr rfl
  intro v _
  rw [placeOrd_div v hj hi,← neg_sub (placeOrd v (Z i)) (placeOrd v (Z j)),Int.natAbs_neg]
  rfl

lemma finite_integral {x : 𝓞 F} (hx : x ≠ 0) :
    {v : Place F | valAt v (algebraMap (𝓞 F) F x) ≠ 1}.Finite := by
  have h : Ideal.span ({x} : Set (𝓞 F)) ≠ 0 := by
    simpa only [Submodule.zero_eq_bot,ne_eq,Ideal.span_singleton_eq_bot] using hx
  apply (Ideal.finite_factors h).subset
  intro v hv
  apply Ideal.dvd_span_singleton.mpr
  by_contra hn
  exact hv ((IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem v).mpr hn)

lemma support_finite {x : F} (hx : x ≠ 0) :
    {v : Place F | placeOrd v x ≠ 0}.Finite := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 F) x
  have ha : a ≠ 0 := fun he => hx (by rw [he]; simp)
  have hb : b ≠ 0 := fun he => hx (by rw [he]; simp)
  apply ((finite_integral ha).union (finite_integral hb)).subset
  intro v hv
  by_contra hn
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at hn
  apply hv
  simp [placeOrd,ord,map_div₀,hn.1,hn.2]

lemma support (s : Finset Ω) (Z : Ω → F) (hn : ∀ i ∈ s, Z i ≠ 0) :
    ∃ S : Finset (Place F), ∀ i ∈ s, ∀ v ∉ S, placeOrd v (Z i) = 0 := by
  have h := s.finite_toSet.biUnion (t := fun i => {v : Place F | placeOrd v (Z i) ≠ 0})
    (fun i hi => support_finite (hn i hi))
  refine ⟨h.toFinset,?_⟩
  intro i hi v hv
  by_contra he
  exact hv (h.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨i,hi,he⟩))

variable {v : Place F} {r : Place F → ℕ} {S U : Finset (Place F)}
variable {b : Place F → Ω → Prop} {R : Place F → Finset F}

def digits (Z : Ω → F) (v : Place F) (j : Ω) := placeOrd v (Z j)

def Local (s : Finset Ω) (p : Ω → A) (Z : Ω → F) (n : ℕ)
    (i : Ω) (v : Place F) (bad : Ω → Prop) (V : Finset F) : Prop :=
  ∀ j ∈ blocks s p i, ¬bad j → ∀ u ∈ blocks s p i, ¬bad u →
    ∀ w ∈ blocks s p i, ¬bad w → ∀ g : ℤ, 0 < g →
      g ≤ (n:ℤ) * (digits Z v w - digits Z v u) → ∃ t ∈ V, Rel (valAt v) g (Z j) t

lemma depth_bound {a b : ℤ} {k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (ht : 0 < θ) (hp : θ ≤ τ) (he : τ*k ≤ ((a-b).natAbs:ℝ)) :
    0 < (n:ℤ) * ((a-b).natAbs:ℤ) ∧
    (n:ℝ)*θ*k ≤ (↑((n:ℤ) * ((a-b).natAbs:ℤ)):ℝ) := by
  have h0 := (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg k)).trans he
  have h1 : (0:ℝ) < (a-b).natAbs := (mul_pos ht (Nat.cast_pos.mpr hk)).trans_le h0
  have hn' : 0 < (a-b).natAbs := Nat.cast_pos.mp h1
  constructor
  · positivity
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg _)

lemma live_close (hn : 0 < n) (ht : 0 < θ) (hp : θ ≤ τ) (hz : Z i ≠ 0)
    (hh : Local s p Z n i v (b v) (R v))
    (hl : Live s p (digits Z v) (b v) (r v) τ i) (hi : i ∈ s)
    (hj : j ∈ blocks s p i) (hb : ¬b v j) :
    Close v (n*θ*r v) (Z j/Z i) ((R v).image (fun t => t/Z i)) := by
  obtain ⟨hr,bi,k,hk,bk,hh'⟩ := hl
  let g : ℤ := (n:ℤ) * ((digits Z v i-digits Z v k).natAbs:ℤ)
  have hg := depth_bound (a := digits Z v i) (b := digits Z v k) hn hr ht hp hh'
  have hi' : i ∈ blocks s p i := cell_iff.mpr ⟨hi,rfl⟩
  have h : ∃ t ∈ R v, Rel (valAt v) g (Z j) t := by
    rcases le_total (digits Z v i) (digits Z v k) with h|h
    · apply hh j hj hb i hi' bi k hk bk g hg.1
      apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg n)
      omega
    · apply hh j hj hb k hk bk i hi' bi g hg.1
      apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg n)
      omega
  obtain ⟨t,hR,he⟩ := h
  refine ⟨t/Z i, mem_image_of_mem _ hR,g,hg.2,?_⟩
  unfold LocalSumProduct.Rel
  rw [div_div_div_cancel_right₀ hz]
  exact he

structure Budget (D τ θ α β ρ : ℝ) (d : ℕ) : Prop where
  theta : 0 < θ
  theta_le : θ ≤ τ
  a : 0 < α
  b : 0 < β
  expensive : 32*d ≤ θ*β
  small : θ + α*D + β*ρ < τ-2*ρ

lemma Budget.control {E X Y W : ℝ} (h : Budget D τ θ α β ρ d)
    (hE : 0 ≤ E) (hX : 0 ≤ X)
    (hy : θ*W ≤ Y) (hc : α*E+β*X ≤ 2*W) :
    E ≤ (2/α)*W ∧ 16*d*X ≤ Y := by
  constructor
  · rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ h.a).mpr
    linarith [mul_nonneg h.b.le hX]
  · have hx : β*X ≤ 2*W := by linarith [mul_nonneg h.a.le hE]
    linarith [mul_le_mul_of_nonneg_left hx h.theta.le,
      mul_le_mul_of_nonneg_right h.expensive hX]

lemma exception_cost {x : F}
    (hu : U ⊆ S) (hm : ∀ v ∈ U, ¬ b v j → Close v (n*θ*r v) x (R v)) :
    wt (exceptions U r n θ x R) r ≤
      missed S (WeightedPlaces.weight logSize r) b j := by
  let w := WeightedPlaces.weight logSize r
  have hw : ∀ v, 0 ≤ w v := fun v =>
    mul_nonneg (logSize_pos v).le (Nat.cast_nonneg _)
  let T := exceptions U r n θ x R
  have ht : T ⊆ S := (filter_subset _ _).trans hu
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht
    (f := fun v => w v * bit (b v) j) (fun v _ _ => mul_nonneg (hw v) (bit_nonneg ..)))
  apply sum_le_sum
  intro v hv
  obtain ⟨hv,he⟩ := mem_filter.mp hv
  have h : b v j := by by_contra hn; exact he (hm v hv hn)
  simp [w,bit,TailWeights.weight,h]

abbrev All (s : Finset Ω) (p : Ω → A) (Z : Ω → F) (n M : ℕ) (D τ ρ L : ℝ) :=
  Data s p Z (fun σ : F →+* ℂ => σ) n M D τ ρ L

omit [NumberField F] in
lemma exact_card {t : Finset Ω} (h : All s p Z n M D τ ρ L)
    (hi : i ∈ s) (ht : t ⊆ blocks s p i) :
    (t.image (fun j => Z j/Z i)).card = t.card := by
  apply card_image_of_injOn
  intro u hu w hw he
  obtain ⟨hu',eu⟩ := cell_iff.mp (ht hu)
  obtain ⟨hw',ew⟩ := cell_iff.mp (ht hw)
  exact h.inj u hu' w hw' (Prod.ext (eu.trans ew.symm) ((div_left_inj' (h.nz i hi)).mp he))

omit [NumberField F] in
lemma arch_cover (h : All s p Z n M D τ ρ L)
    (hi : i ∈ s) (hj : j ∈ blocks s p i) (σ : F →+* ℂ) :
    ‖σ (Z j/Z i)‖ ≤ 2 := by
  obtain ⟨hj,he⟩ := cell_iff.mp hj
  rw [map_div₀]
  exact (InfiniteScales.index_ratio ((map_ne_zero σ).mpr (h.nz _ hj))
    ((map_ne_zero σ).mpr (h.nz _ hi)) (congrFun (h.arch j hj i hi he) σ)).2

lemma local_data (h : All s p Z n M D τ ρ L) :
    ∃ (b : Place F → Ω → Prop) (r : Place F → ℕ),
    (∀ v, mass s (b v) ≤ ρ*s.card) ∧
    (∀ v, TailPosterior.Variation s p (digits Z v) D τ (r v)) ∧
    ∀ i ∈ s, ∃ R : Place F → Finset F, ∀ v, (0:F) ∉ R v ∧ (R v).card ≤ M ∧
      Local s p Z n i v (b v) (R v) := by
  choose b hb using fun v => (h.localInfo (valAt v)).1
  choose r hr using fun v => (h.localInfo (valAt v)).2
  refine ⟨b,r,fun v => (hb v).1,hr,?_⟩
  intro i hi
  choose R hR using fun v => (hb v).2 i hi
  exact ⟨R,hR⟩

def HasLists (E : Finset F) (d n M : ℕ) (C₀ θ : ℝ) :=
  ∃ S U r R, Lists E d n M C₀ θ S U r R

/-- The positive-weight and zero-weight cases are both included. The depth multiplier
and the bound for the cost of a ratio are independent of the number of centres. -/
theorem extract_lists (h : All s p Z n M D τ ρ L) (hn : 0 < n)
    (a : Budget D τ θ α β ρ d) :
    ∃ E : Finset F, L ≤ Real.log (2 * (E.card:ℝ)) ∧ HasLists E d n M (2/α) θ := by
  obtain ⟨S,hs⟩ := support s Z h.nz
  obtain ⟨b,r,hb,hv,hlist⟩ := local_data h
  obtain ⟨i,hi,hne,hw,t,ht,hcard,hfee⟩ := extract (s := s) (p := p) (S := S)
    (fun v _ => hv v) (fun v _ => logSize_pos v) (fun v _ => hb v)
    a.a.le a.b.le (a.theta.trans_le a.theta_le) a.theta a.small h.positive
  obtain ⟨R,hR⟩ := hlist _ hi
  let U := active s p S (digits Z) b r τ i
  let R' := fun v => (R v).image (fun t => t/Z i)
  let E := t.image (fun j => Z j/Z i)
  have hu : U ⊆ S := filter_subset _ _
  have hnz := h.nz _ hi
  have hwt : θ * wt S r ≤ wt U r := hw
  have hc : ∀ j ∈ t, cost S (Z j/Z i) ≤ (2/α)*wt S r ∧
      16*d*wt (exceptions U r n θ (Z j/Z i) R') r ≤ wt U r := by
    intro j hj
    have hzj := h.nz _ (cell_iff.mp (ht hj)).1
    have hl := fun (v : Place F) (_ : v ∈ S) => (logSize_pos v).le
    obtain ⟨h1,h2⟩ := a.control (energy_nonneg hl (digits Z) i j)
      (missed_nonneg (weight_nonneg hl r) b j) hwt (hfee j hj)
    rw [cost_ratio S hnz hzj]
    refine ⟨h1,le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h2⟩
    apply exception_cost hu
    intro v hv bj
    exact live_close hn a.theta a.theta_le hnz (hR v).2.2
      (mem_filter.mp hv).2 hi (ht hj) bj
  refine ⟨E,?_,S,U,r,R',hu,fun v hv => (mem_filter.mp hv).2.1,hwt,?_,?_,?_,?_,?_,?_⟩
  · apply ((h.size i hi).resolve_left hne).trans
    apply Real.log_le_log (co_pos hi p)
    unfold E
    rw [exact_card h hi ht]
    change ((blocks s p i).card:ℝ) ≤ _
    exact_mod_cast hcard
  · intro he
    obtain ⟨j,hj,he⟩ := mem_image.mp he
    exact div_ne_zero (h.nz _ (cell_iff.mp (ht hj)).1) hnz he
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact arch_cover h hi (ht hj)
  · intro x hx v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have hj' := (cell_iff.mp (ht hj)).1
    rw [placeOrd_div v (h.nz _ hj') hnz,hs j hj' v hv,hs i hi v hv,sub_zero]
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact (hc _ hj).1
  · intro v _
    refine ⟨?_,card_image_le.trans (hR v).2.1⟩
    intro he
    obtain ⟨t,ht,he⟩ := mem_image.mp he
    exact div_ne_zero (fun ht' => (hR v).1 (ht' ▸ ht)) hnz he
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact (hc _ hj).2

end
end ResidueSupport
