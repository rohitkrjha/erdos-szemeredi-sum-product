import SlotCounts

/- The finite sets of input monomials and forbidden output coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace MonomialGrid
noncomputable section
open Classical Finset SlotCounts
open Finsupp (weight)

variable {ι : Type} [Fintype ι] {s p D B L : ℕ}
variable {x y : Expn ι s}

lemma mem_sublevel {α : Type} {N x : α →₀ ℕ} {e : α → ℕ} :
    x ∈ sublevel N e L ↔ x ≤ N ∧ weight e x ≤ L := by
  simp [sublevel]

def takePos (x : Expn ι s) : Expn ι s :=
  Finsupp.equivFunOnFinite.symm fun r => if r.2.val = 0 then 0 else x r

def fill (x : Expn ι s) (b : ι → ℕ) : Expn ι s :=
  Finsupp.equivFunOnFinite.symm fun r => if r.2.val = 0 then b r.1 else x r

lemma pos_apply (x : Expn ι s) (r : Slot ι s) :
    takePos x r = if r.2.val = 0 then 0 else x r := rfl

lemma fill_apply (x : Expn ι s) (b : ι → ℕ) (r : Slot ι s) :
    fill x b r = if r.2.val = 0 then b r.1 else x r := rfl

lemma split_weight (w : Slot ι s → ℕ) (x : Expn ι s) :
    weight w x = ∑ i, (w (i,0)*x (i,0) + ∑ j : Fin s, w (idx i j)*x (idx i j)) := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succ]
  simp [idx,mul_comm]

lemma weight_formula (p : ℕ) (x : Expn ι s) :
    weight (wt p) x = ∑ i, (x (i,0) + Z p i x) := by
  rw [split_weight]
  apply sum_congr rfl
  intro i _
  simp [Z,EnergySample.stat,step,wt,idx]

lemma energy_formula (p : ℕ) (x : Expn ι s) :
    weight (energy p) x = ∑ i, ∑ j : Fin s, energy p (idx i j)*x (idx i j) := by
  rw [split_weight]
  simp [energy]

lemma pos_energy (p : ℕ) (x : Expn ι s) :
    weight (energy p) (takePos x) = weight (energy p) x := by
  rw [energy_formula,energy_formula]
  simp [idx,pos_apply]

lemma fill_energy (p : ℕ) (x : Expn ι s) (b : ι → ℕ) :
    weight (energy p) (fill x b) = weight (energy p) x := by
  rw [energy_formula,energy_formula]
  simp [idx,fill_apply]

lemma pos_z (p : ℕ) (i : ι) (x : Expn ι s) : Z p i (takePos x) = Z p i x := by
  simp [Z,EnergySample.stat,pos_apply,idx]

lemma fill_z (p : ℕ) (i : ι) (x : Expn ι s) (b : ι → ℕ) :
    Z p i (fill x b) = Z p i x := by
  simp [Z,EnergySample.stat,fill_apply,idx]

lemma pos_mem (hp : 1 ≤ p) (hw : weight (wt p) x ≤ B)
    (he : weight (energy p) x ≤ L) : takePos x ∈ grid ι s p B L := by
  refine mem_sublevel.mpr ⟨?_,(pos_energy _ _).trans_le he⟩
  intro r
  rw [pos_apply,box_at]
  split
  · exact le_rfl
  exact (Finsupp.le_weight (wt p) (show wt p r ≠ 0 from (pow_pos hp _).ne') x).trans hw

lemma grid_zero {G : Finset (Expn ι s)} (hG : G ⊆ grid ι s p B L) {x : Expn ι s}
    (hx : x ∈ G) (i : ι) : x (i,0) = 0 := by
  apply Nat.eq_zero_of_le_zero
  have h := (mem_sublevel.mp (hG hx)).1 (i,0)
  simpa [box_at] using h

def blocks (G : Finset (Expn ι s)) (C : ℕ) : Finset (Expn ι s) :=
  (G ×ˢ (univ : Finset (ι → Fin (C+1)))).image fun z => fill z.1 (fun i => (z.2 i).val)

lemma mem_blocks {C : ℕ} {G : Finset (Expn ι s)} :
    x ∈ blocks G C ↔ ∃ y ∈ G, ∃ b : ι → ℕ, (∀ i, b i ≤ C) ∧ fill y b = x := by
  constructor
  · intro hx
    obtain ⟨⟨y,b⟩,hy,he⟩ := mem_image.mp hx
    exact ⟨y,(mem_product.mp hy).1,_,fun i => Nat.le_of_lt_succ (b i).isLt,he⟩
  rintro ⟨y,hy,b,hb,rfl⟩
  exact mem_image.mpr ⟨(y,fun i => ⟨b i,Nat.lt_succ_of_le (hb i)⟩),
    mem_product.mpr ⟨hy,mem_univ _⟩,rfl⟩

lemma count {G : Finset (Expn ι s)} (hG : G ⊆ grid ι s p B L) (C : ℕ) :
    (blocks G C).card = G.card * (C+1)^Fintype.card ι := by
  have hin : Set.InjOn (fun z : Expn ι s × (ι → Fin (C+1)) =>
      fill z.1 (fun i => (z.2 i).val)) ↑(G ×ˢ (univ : Finset (ι → Fin (C+1)))) := by
    rintro ⟨x,a⟩ hx ⟨y,b⟩ hy he
    apply Prod.ext
    · ext r
      rcases r with ⟨i,j⟩
      refine Fin.cases ?_ (fun k => ?_) j
      · exact (grid_zero hG (mem_product.mp hx).1 i).trans
          (grid_zero hG (mem_product.mp hy).1 i).symm
      · simpa [fill_apply] using DFunLike.congr_fun he (i,k.succ)
    funext i
    exact Fin.ext (by simpa [fill_apply] using DFunLike.congr_fun he (i,0))
  rw [blocks,card_image_of_injOn hin,card_product,card_univ,Fintype.card_fun,Fintype.card_fin]

lemma full {G : Finset (Expn ι s)} (hp : 1 ≤ p) (hw : weight (wt p) x ≤ B)
    (hx : takePos x ∈ G) : x ∈ blocks G B := by
  apply mem_blocks.mpr
  refine ⟨_,hx,fun i => x (i,0),fun i => ?_,?_⟩
  · exact (Finsupp.le_weight (wt p) (show wt p (i,(0 : Fin (s+1))) ≠ 0 from
      (pow_pos hp _).ne') x).trans hw
  ext ⟨i,j⟩
  refine Fin.cases ?_ (fun k => ?_) j <;> simp [fill_apply,pos_apply]

structure Choices (ι : Type) [Fintype ι] (s p D Q : ℕ) (U V : Finset (Expn ι s)) (L : ℕ) : Prop where
  input : ∀ x ∈ U, weight (wt p) x ≤ 3 * Fintype.card ι * D ∧ weight (energy p) x ≤ L
  output : ∀ x, weight (wt p) x ≤ 6 * Fintype.card ι * D → weight (energy p) x ≤ L →
    x ∉ V → Regular p D x
  fewer : Q * V.card < U.card

def penalty (ι : Type) [Fintype ι] (Q : ℕ) :=
  Q * (6 * Fintype.card ι)^Fintype.card ι + 1

lemma separate {m Q a b : ℕ} (hm : 0 < m) (D : ℕ)
    (h : (Q*(6*m)^m+1)*a < b+a) :
    Q*(a * (6*m*D+1)^m) < b * (D+1)^m := by
  have hh : 6*m*D + 1 ≤ 6*m*(D+1) := by rw [mul_add,mul_one]; omega
  rw [add_mul,one_mul] at h
  calc
    _ ≤ Q*(a*(6*m*(D+1))^m) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh m))
    _ = (Q*(6*m)^m*a)*(D+1)^m := by rw [mul_pow]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_add_lt_add_right h) (by positivity)

theorem choose_sets [Nonempty ι] {Q : ℕ} (hp : 1 ≤ p) (hs : 0 < s)
    (hh : 128*(penalty ι Q:ℝ)*Fintype.card ι < (harmonic s:ℝ))
    (h : 1 ≤ (harmonic s:ℝ)) (hd : D = unitSize s*p^s) :
    ∃ U V L, Choices ι s p D Q U V L := by
  let B := 6 * Fintype.card ι * D
  have hb : D ≤ B := Nat.le_mul_of_pos_left _ (by have := Fintype.card_pos (α := ι); positivity)
  obtain ⟨L,hL⟩ := mostly_regular hp hs h hh hd hb
  let S := grid ι s p B L
  let A := S.filter (atypical p D)
  let G := S.filter fun x => ¬atypical p D x
  have hg : G ⊆ grid ι s p B L := filter_subset _ _
  have ha : A ⊆ grid ι s p B L := filter_subset _ _
  refine ⟨blocks G D,blocks A B,L,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,b,hb,rfl⟩ := mem_blocks.mp hx
    have ht : Regular p D y := not_not.mp (mem_filter.mp hy).2
    refine ⟨?_,(fill_energy _ _ _).trans_le (mem_sublevel.mp (hg hy)).2⟩
    rw [weight_formula]
    calc
      _ ≤ ∑ _ : ι, (3*D) := by
        apply sum_le_sum
        intro i _
        rw [fill_z,fill_apply,ite_eq_left (by rfl)]
        have := ht i
        have hb' := hb i
        dsimp
        omega
      _ = _ := by rw [sum_const,card_univ,smul_eq_mul]; ring
  · intro x hw he hn
    by_contra hnot
    apply hn
    apply full hp hw
    refine mem_filter.mpr ⟨pos_mem hp hw he,?_⟩
    simpa only [atypical,Regular,pos_z] using hnot
  rw [count hg,count ha]
  apply separate Fintype.card_pos D
  have he : G.card + A.card = S.card := by
    rw [add_comm]
    exact card_filter_add_card_filter_not (atypical p D)
  rw [he]
  exact hL

theorem data (ι : Type) [Fintype ι] [Nonempty ι] (Q : ℕ) :
    ∃ s T : ℕ, 0 < s ∧ s+1 ≤ T ∧ ∀ p : ℕ, 1 ≤ p →
      ∃ U V L, Choices ι s p (T*p^s) Q U V L := by
  obtain ⟨s,hs,h⟩ := large_s (max 1 (128*(penalty ι Q:ℝ)*Fintype.card ι))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp h
  refine ⟨s,unitSize s,hs,?_,fun p hp => choose_sets hp hs h2 h1.le rfl⟩
  have he := Nat.le_ceil (4*(s:ℝ)*(harmonic s:ℝ))
  have h' : (1:ℝ) ≤ s := Nat.one_le_cast.mpr hs
  unfold unitSize
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_add,Nat.cast_one]
  nlinarith

open MvPolynomial
variable {R J : Type} [Field R]

def encode (U : Finset (Expn ι s)) : (↥U → R) →ₗ[R] MvPolynomial (Slot ι s) R where
  toFun c := ∑ x : ↥U, monomial x.val (c x)
  map_add' := by intro c d; simp only [Pi.add_apply,map_add,sum_add_distrib]
  map_smul' := by intro t c; simp only [Pi.smul_apply,smul_sum,RingHom.id_apply,map_smul]

omit [Fintype ι] in
lemma coeff_encode (U : Finset (Expn ι s)) (c : ↥U → R) (x : ↥U) :
    (encode U c).coeff x.val = c x := by
  change (∑ y : ↥U, monomial y.val (c y)).coeff x.val = c x
  rw [coeff_sum,sum_eq_single x]
  · simp
  · intro y _ hy
    simp [coeff_monomial,show y.val ≠ x.val from fun h => hy (Subtype.ext h)]
  · simp

omit [Fintype ι] in
lemma member (U : Finset (Expn ι s)) (c : ↥U → R) :
    (encode U c).support ⊆ U := by
  intro x hx
  obtain ⟨y,_,hy⟩ := mem_biUnion.mp (support_sum
    (f := fun y : ↥U => monomial y.val (c y)) (s := univ) hx)
  rw [mem_support_iff,coeff_monomial] at hy
  split at hy
  · rename_i he
    rw [← he]
    exact y.property
  exact (hy rfl).elim

omit [Fintype ι] in
theorem eliminate [Fintype J] (U V : Finset (Expn ι s))
    (F : J → MvPolynomial (Slot ι s) R →ₗ[R] MvPolynomial (Slot ι s) R)
    (h : Fintype.card J * V.card < U.card) :
    ∃ f : MvPolynomial (Slot ι s) R, f ≠ 0 ∧ f.support ⊆ U ∧
      ∀ j x, x ∈ (F j f).support → x ∉ V := by
  let L : (↥U → R) →ₗ[R] ((J × ↥V) → R) :=
    LinearMap.pi fun z => (lcoeff R z.2.val).comp ((F z.1).comp (encode U))
  have hd : Module.finrank R ((J × ↥V) → R) < Module.finrank R (↥U → R) := by
    simpa [Module.finrank_pi,Fintype.card_prod] using h
  obtain ⟨c,hc,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hd)
  refine ⟨encode U c,?_,member U c,?_⟩
  · intro hz
    apply hn
    funext x
    rw [← coeff_encode U c x,hz]
    simp
  intro j x hx hv
  exact mem_support_iff.mp hx (congrFun (LinearMap.mem_ker.mp hc) (j,⟨x,hv⟩))
end
end MonomialGrid
