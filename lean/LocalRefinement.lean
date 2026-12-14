import FiniteScales
import InfiniteScales
import RetainedEntropy

/- Glue the local lists over the full partition, with quantitative information left over. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LocalRefinement
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
open RectanglePartitions ComparisonEngine RetainedEntropy LocalSumProduct
open FiniteScales (Val)
variable {I J F Λ : Type} [Field F] {r : Finset I} {b : Finset J}
variable {x z : I → F} {y : J → F} {K : ℕ → ℕ} {m n d M : ℕ} {δ L ρ c : ℝ}
variable {v : Val F} {σ : Λ → F →+* ℂ} {Z : Ω → F}

def loss (m : ℕ) (c : ℝ) : ℝ := (8*m+5)*c

def finiteCap (K : ℕ → ℕ) (n : ℕ) := K (2*n+3)^2 * K (2*n+4)^2

def profile (σ : Λ → F →+* ℂ) (Z : Ω → F) (i : Ω) (k : Λ) :=
  InfiniteScales.index (σ k (Z i))

def Addresses (s : Finset Ω) (p : Ω → A) (Z : Ω → F) (v : Val F)
    (n M : ℕ) (ρ : ℝ) : Prop :=
  ∃ B : Ω → Prop, mass s B ≤ ρ * s.card ∧
  ∀ i ∈ s, ∃ R : Finset F, (0:F) ∉ R ∧ R.card ≤ M ∧
    ∀ j ∈ blocks s p i, ¬ B j → ∀ u ∈ blocks s p i, ¬ B u →
    ∀ w ∈ blocks s p i, ¬ B w → ∀ g : ℤ, 0 < g →
      g ≤ (n:ℤ) * (ord v (Z w) - ord v (Z u)) → ∃ t ∈ R, Rel v g (Z j) t

structure Setup (δ L c ρ : ℝ) (K : ℕ → ℕ) (m d : ℕ) : Prop where
  ep : 0 < allowance δ
  cp : 0 < c
  cs : c ≤ 1/4
  inc : StrictMono K
  two : 2 ≤ K 0
  gap : ∀ j, Gap (allowance δ) c (K j) (K (j+1))
  localLoss : loss m c ≤ ρ
  globalLoss : d * ρ ≤ δ/16
  cap : Real.log (K m) ≤ δ*L/8
  tags : Real.log (↑(InfiniteScales.archCap K ^ d):ℝ) ≤ δ*L/2
  pay : 1 + 8/c ≤ allowance δ*L

def IsHard (x z : I → F) (y : J → F) (δ c : ℝ) (K : ℕ → ℕ)
    (m : ℕ) (s : Finset (I × J)) :=
  Hard (side x) (addObs x z y) (mulObs x z y) (allowance δ) c (Real.log (K m)) s

variable {t : Finset (I × J)}

lemma Addresses.refine {q : Ω → B} (h : Addresses s p Z v n M ρ)
    (hd : det s q p) : Addresses s q Z v n M ρ := by
  obtain ⟨bad,hb,hr⟩ := h
  refine ⟨bad,hb,?_⟩
  intro i hi
  have hs : blocks s q i ⊆ blocks s p i := by
    intro j hj
    obtain ⟨hj,he⟩ := cell_iff.mp hj
    exact cell_iff.mpr ⟨hj,hd j hj i hi he⟩
  obtain ⟨R,h0,hm,hh⟩ := hr _ hi
  exact ⟨R,h0,hm,fun j hj bj u hu bu w hw bw =>
    hh j (hs hj) bj u (hs hu) bu w (hs hw) bw⟩

lemma Setup.rho (h : Setup δ L c ρ K m d) : 0 ≤ ρ := by
  apply le_trans _ h.localLoss
  unfold loss
  have := h.cp
  positivity

lemma Setup.make (h : Setup δ L c ρ K m d) (hz : ∀ i, z i ≠ 0)
    (ht : IsHard x z y δ c K m t) :
    ∃ r : Finset I, ∃ b : Finset J, t = r ×ˢ b ∧
      Context r b x z y (allowance δ) c K m := by
  have he : t.Nonempty := nonempty_iff_ne_empty.mpr
    (fun hu => ht.2.1 (by rw [hu]; apply easy_empty))
  refine ⟨_,_,ht.1.product.symm,he.image _,he.image _,fun i _ => hz i,
    h.cp,h.cs,h.ep,h.inc,le_trans (by decide : 1 ≤ 2) h.two,h.gap,?_⟩
  rw [ht.1.product]
  exact ht

lemma missing {r' : Finset I} (_hr : r' ⊆ r) (b : Finset J)
    (h : ((r \ r').card : ℝ) ≤ ρ * r.card) :
    mass (r ×ˢ b) (fun i => i.1 ∉ r') ≤ ρ * (r ×ˢ b).card := by
  have he : ((r ×ˢ b).filter (fun i => i.1 ∉ r')) = (r \ r') ×ˢ b := by
    ext i
    simp only [mem_filter,mem_product,mem_sdiff]
    tauto
  rw [SeparateHistories.mass_of_decision,he,card_product,card_product,Nat.cast_mul,
    Nat.cast_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

lemma one_arch (h : Setup δ L c ρ K m d) (hz : ∀ i, z i ≠ 0)
    (ht : IsHard x z y δ c K m t) (hm : 4 ≤ m) (φ : F →+* ℂ) :
    ∃ S : F → Finset ℤ, (∀ a, (S a).card ≤ InfiniteScales.archCap K) ∧
      mass t (fun i => InfiniteScales.index (φ (z i.1)) ∉ S (T x z i.1)) ≤ ρ*t.card := by
  obtain ⟨r,b,rfl,ctx⟩ := h.make hz ht
  obtain ⟨a,ha,hs,R,hR,he⟩ := InfiniteScales.arch_lists φ ctx hm h.two
  refine ⟨R,hR,le_trans (mass_mono ?_) (missing ha b
    (hs.trans (mul_le_mul_of_nonneg_right h.localLoss (Nat.cast_nonneg _))))⟩
  intro i _ hi hi'
  exact hi (he _ hi')

lemma arch_size : (1:ℕ) ≤ InfiniteScales.archCap K := by
  unfold InfiniteScales.archCap
  omega

lemma arch_cover [Fintype Λ] (h : Setup δ L c ρ K m d)
    (hz : ∀ i, z i ≠ 0) (ht : IsHard x z y δ c K m t)
    (hm : 4 ≤ m) (σ : Λ → F →+* ℂ) (hd : Fintype.card Λ ≤ d) :
    ∃ S : Λ → F → Finset ℤ, (∀ k a, (S k a).card ≤ InfiniteScales.archCap K) ∧
      (t.card:ℝ) ≤ mass t (fun i => ∀ k, profile σ (side z) i k ∈ S k (T x z i.1)) +
        d * ρ * t.card := by
  choose S hS using fun k => one_arch h hz ht hm (σ k)
  let P : I × J → Prop := fun i => ∀ k, profile σ (side z) i k ∈ S k (T x z i.1)
  refine ⟨S,fun k => (hS k).1,?_⟩
  have hv := mass_union (s := t)
    (P := fun k i => profile σ (side z) i k ∉ S k (T x z i.1))
    (R := ρ*t.card) (fun k => (hS k).2)
  have hb : mass t (fun i => ¬ P i) ≤ d * ρ * t.card := by
    simp only [P,not_forall]
    rw [mul_assoc]
    exact hv.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd)
      (mul_nonneg h.rho (Nat.cast_nonneg _)))
  apply le_trans _ (add_le_add le_rfl hb)
  change _ ≤ mass t P + mass t (fun i => ¬P i)
  rw [SeparateHistories.mass_of_decision,SeparateHistories.mass_of_decision,
    ← Nat.cast_add,card_filter_add_card_filter_not]

/-- Control inside one block, used only when the block is hard. -/
lemma block_addresses (h : Setup δ L c ρ K (2*n+4) d) (hz : ∀ i, z i ≠ 0)
    (v : Val F) (x : I → F) (y : J → F) (t : Finset (I × J)) :
    ∃ (bad : I × J → Prop) (R : Finset F), mass t bad ≤ ρ*t.card ∧
      (0:F) ∉ R ∧ R.card ≤ finiteCap K n ∧
      (IsHard x z y δ c K (2*n+4) t →
       ∀ i ∈ t, ¬bad i → ∀ u ∈ t, ¬bad u → ∀ w ∈ t, ¬bad w →
         T x z u.1 = T x z w.1 →
         ∀ g : ℤ, 0 < g → g ≤ (n:ℤ) * (ord v (z w.1) - ord v (z u.1)) →
           ∃ a ∈ R, Rel v g (z i.1) a) := by
  by_cases ht : IsHard x z y δ c K (2*n+4) t
  · obtain ⟨r,b,rfl,ctx⟩ := h.make hz ht
    obtain ⟨A,hA,hm,R,h0,hR,hh⟩ := FiniteScales.finite_lists v ctx h.two
    exact ⟨fun i => i.1 ∉ A,R,missing hA b
      (hm.trans (mul_le_mul_of_nonneg_right h.localLoss (Nat.cast_nonneg _))),
      h0,hR,fun _ i _ bi u _ bu w _ bw =>
        hh i.1 (not_not.mp bi) u.1 (not_not.mp bu) w.1 (not_not.mp bw)⟩
  · refine ⟨fun _ => False,∅,?_,by simp,by simp,fun ht' => (ht ht').elim⟩
    simpa [mass_card] using mul_nonneg h.rho (Nat.cast_nonneg t.card : (0:ℝ) ≤ t.card)

variable [Fintype I] [Fintype J] {ℓ : I × J → A} {q : I × J → B}

lemma all_addresses (h : Setup δ L c ρ K (2*n+4) d) (hz : ∀ i, z i ≠ 0)
    (v : Val F) (hl : det univ q ℓ)
    (hw : det univ q (mulObs x z y))
    (hp : ∀ i, ¬ IsHard x z y δ c K (2*n+4) (blocks univ ℓ i) →
      ∀ j, q j = q i → j = i) :
    Addresses univ q (side z) v n (finiteCap K n) ρ := by
  choose B R hB using fun a => block_addresses h hz v x y (cell univ ℓ a)
  let bad := fun i => B (ℓ i) i
  have hb : mass univ bad ≤ ρ*(univ : Finset (I × J)).card := by
    apply mass_glue (p := ℓ)
    intro a
    apply le_trans _ (hB a).1
    apply mass_mono
    intro i hi
    unfold bad
    rw [(cell_iff.mp hi).2]
    exact id
  refine ⟨bad,hb,?_⟩
  intro i hi
  have hs : ∀ j ∈ blocks univ q i, ¬bad j →
      j ∈ cell univ ℓ (ℓ i) ∧ ¬ B (ℓ i) j ∧ T x z j.1 = T x z i.1 := by
    intro j hj bj
    obtain ⟨hj,he⟩ := cell_iff.mp hj
    have hk := hl j hj i hi he
    unfold bad at bj
    rw [hk] at bj
    exact ⟨cell_iff.mpr ⟨hj,hk⟩,bj,(Prod.mk.inj (hw j hj i hi he)).1⟩
  obtain ⟨_,h0,hR,hprec⟩ := hB (ℓ i)
  refine ⟨R (ℓ i),h0,hR,?_⟩
  intro j hj bj u hu bu w hw' bw g hg hg'
  by_cases ha : IsHard x z y δ c K (2*n+4) (blocks univ ℓ i)
  · obtain ⟨hj',bj',_⟩ := hs j hj bj
    obtain ⟨hu',bu',eu⟩ := hs u hu bu
    obtain ⟨hw'',bw',ew⟩ := hs w hw' bw
    exact hprec ha j hj' bj' u hu' bu' w hw'' bw' (eu.trans ew.symm) g hg hg'
  · rw [hp i ha u (cell_iff.mp hu).2,hp i ha w (cell_iff.mp hw').2,sub_self,
      mul_zero] at hg'
    exact (hg.not_ge hg').elim

variable [Fintype Λ]

abbrev Stage (Ω F Λ : Type) := (((F × F) × Finset Ω) × (Λ → ℤ)) × Option Ω

lemma whole_arch (h : Setup δ L c ρ K m d) (hz : ∀ i, z i ≠ 0)
    (hm : 4 ≤ m) (x : I → F) (y : J → F) (ℓ : I × J → A)
    (σ : Λ → F →+* ℂ) (hd : Fintype.card Λ ≤ d) :
    ∃ P : I × J → Prop,
      (∀ i, P i → IsHard x z y δ c K m (blocks univ ℓ i)) ∧
      (∀ a, IsHard x z y δ c K m (cell univ ℓ a) →
        ((cell univ ℓ a).card:ℝ) ≤ mass (cell univ ℓ a) P + d*ρ*(cell univ ℓ a).card) ∧
      info (univ.filter P) (profile σ (side z)) (pair (mulObs x z y) ℓ) ≤
        (univ.filter P).card * Real.log (↑(InfiniteScales.archCap K ^ d):ℝ) := by
  have has : ∀ a, ∃ S : Λ → F → Finset ℤ,
      (∀ k b, (S k b).card ≤ InfiniteScales.archCap K) ∧
      (IsHard x z y δ c K m (cell univ ℓ a) →
       ((cell univ ℓ a).card:ℝ) ≤
         mass (cell univ ℓ a) (fun i => ∀ k, profile σ (side z) i k ∈ S k (T x z i.1)) +
         d*ρ*(cell univ ℓ a).card) := by
    intro a
    by_cases ht : IsHard x z y δ c K m (cell univ ℓ a)
    · obtain ⟨S,hS,hs⟩ := arch_cover h hz ht hm σ hd
      exact ⟨S,hS,fun _ => hs⟩
    · exact ⟨fun _ _ => ∅,by simp,fun ht' => (ht ht').elim⟩
  choose S hS using has
  let P : I × J → Prop := fun i => IsHard x z y δ c K m (blocks univ ℓ i) ∧
    ∀ k, profile σ (side z) i k ∈ S (ℓ i) k (T x z i.1)
  refine ⟨P,fun i hi => hi.1,?_,?_⟩
  · intro a ha
    apply ((hS a).2 ha).trans
    apply add_le_add _ le_rfl
    apply mass_mono
    intro i hi hh
    unfold P blocks
    rw [(cell_iff.mp hi).2]
    exact ⟨ha,hh⟩
  · apply vector_info hd arch_size
    intro a w k
    refine ⟨S a k w.1,(hS a).1 k _,?_⟩
    intro i hi he hw
    have hv : T x z i.1 = w.1 := congrArg Prod.fst hw
    rw [← he,← hv]
    have hiP : P i := by simpa only [mem_filter,mem_univ,true_and] using hi
    exact hiP.2 k

lemma mask_eq {q : Ω → A} (hn : i ∉ s) (he : mask s q j = mask s q i) : j = i := by
  have hh : (if j ∈ s then none else some j) = (if i ∈ s then none else some i) :=
    (Prod.mk.inj he).2
  rw [ite_eq_right hn] at hh
  split at hh
  · contradiction
  exact Option.some.inj hh

/-- A single partition for every finite-place list and every archimedean bound. -/
theorem initial (h : Setup δ L c ρ K (2*n+4) d) (hz : ∀ i, z i ≠ 0)
    (σ : Λ → F →+* ℂ) (hd : Fintype.card Λ ≤ d)
    (hs : Scarcity univ (side x) (addObs x z y) (mulObs x z y) δ L) :
    ∃ q : I × J → Stage (I × J) F Λ,
      det univ q (mulObs x z y) ∧ det univ q (profile σ (side z)) ∧
      50 * allowance δ * (univ : Finset (I × J)).card * L ≤ vol univ q ∧
      ∀ v : Val F, Addresses univ q (side z) v n (finiteCap K n) ρ := by
  let m := 2*n+4
  let U := addObs x z y
  let W := mulObs x z y
  let X := side (J := J) x
  let g := profile σ (side (J := J) z)
  obtain ⟨ℓ,hcost,hl⟩ := divide X U W (Real.log (K m)) h.cp h.ep.le box_univ
  obtain ⟨P,hP,hA,hg⟩ := whole_arch h hz (by omega) x y ℓ σ hd
  let q := mask (univ.filter P) (pair (pair W ℓ) g)
  have hd0 : det univ q (pair (pair W ℓ) g) := mask_prior _ _ _
  have hw : det univ q W := (hd0.trans first_det).trans first_det
  refine ⟨q,hw,hd0.trans second_det,?_,?_⟩
  · have ht : (1:ℝ) ≤ K m := by
      exact_mod_cast (show 1 ≤ K m from (show 1 ≤ 2 by decide).trans
        (h.two.trans (h.inc.monotone (Nat.zero_le m))))
    apply surviving hs (mul_nonneg (Nat.cast_nonneg _) h.rho) h.globalLoss
      (Real.log_nonneg ht) h.cap h.tags h.pay hcost _ hg
    intro a
    by_cases hn : (cell univ ℓ a).Nonempty
    · obtain ⟨i,hi⟩ := hn
      obtain ⟨hi,rfl⟩ := cell_iff.mp hi
      exact (hl i (mem_univ _)).imp id (hA (ℓ i))
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact Or.inl (easy_empty X U _)
  · intro v
    apply all_addresses h hz v ((hd0.trans first_det).trans second_det) hw
    intro i hi j he
    have hn : i ∉ univ.filter P := fun h' => hi (hP i (mem_filter.mp h').2)
    exact mask_eq hn he

lemma choose_setup (hδ : 0 < δ) (hr : 0 < ρ) (hs : d*ρ ≤ δ/16) (m : ℕ) :
    ∃ (c : ℝ) (K : ℕ → ℕ) (L₀ : ℝ),
      ∀ L ≥ L₀, Setup δ L c ρ K m d := by
  let c := min (1/4) (ρ/(8*(m:ℝ)+5))
  have hcp : 0 < c := by unfold c; positivity
  have he := allowance_pos hδ
  obtain ⟨K,hK,h1,hg⟩ := choose_thresholds _ _ he hcp
  let K' := fun j => K (j+1)
  let H := Real.log (K' m)
  let T := Real.log (↑(InfiniteScales.archCap K' ^ d):ℝ)
  refine ⟨c,K',max (max (8*H/δ) (2*T/δ)) ((1+8/c)/allowance δ),?_⟩
  intro L hL
  obtain ⟨hL,h3⟩ := max_le_iff.mp hL
  obtain ⟨h4,h5⟩ := max_le_iff.mp hL
  refine ⟨he,hcp,min_le_left _ _,fun a b hab => hK (Nat.succ_lt_succ hab),
    (h1 0).trans_lt (hK (show 0 < 1 by decide)),fun j => hg (j+1),?_,hs,?_,?_,?_⟩
  · unfold loss
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  · change H ≤ _
    linarith [(div_le_iff₀ hδ).mp h4]
  · change T ≤ _
    linarith [(div_le_iff₀ hδ).mp h5]
  · linarith [(div_le_iff₀ he).mp h3]

end
end LocalRefinement
