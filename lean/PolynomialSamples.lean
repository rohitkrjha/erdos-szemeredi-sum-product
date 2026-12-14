import DegreeCalculus

/- Thinning a finite sample so that polynomial tests stay nonzero on a strict majority. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace PolynomialSamples
noncomputable section
open Classical Finset MvPolynomial

variable {ι κ μ : Type} {B D : ℕ}
open DegreeCalculus Module
variable {V : Type} [AddCommGroup V] [Module ℚ V] {s t : Finset κ}
variable {L : κ → V →ₗ[ℚ] ℚ}

def zeros (s : Finset κ) (L : κ → V →ₗ[ℚ] ℚ) : Submodule ℚ V where
  carrier := {z | ∀ x ∈ s, L x z = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro f g hf hg x hx
    rw [map_add,hf x hx,hg x hx,add_zero]
  smul_mem' := by
    intro a f hf x hx
    rw [map_smul,hf x hx,smul_zero]

def Rich (s : Finset κ) (L : κ → V →ₗ[ℚ] ℚ) :=
  ∀ t ⊆ s, s.card ≤ 2*t.card → ∀ z : V,
    (∀ x ∈ t, L x z = 0) → ∀ x ∈ s, L x z = 0

variable [FiniteDimensional ℚ V]
def merit (L : κ → V →ₗ[ℚ] ℚ) (t : Finset κ) :=
  3 ^ finrank ℚ (zeros t L) * t.card

theorem thin (s : Finset κ) (L : κ → V →ₗ[ℚ] ℚ) {N : ℕ} (hn : 0 < N)
    (hs : 3^finrank ℚ V * N ≤ s.card) :
    ∃ t ⊆ s, N ≤ t.card ∧ Rich t L := by
  obtain ⟨t,ht,hm⟩ := s.powerset.exists_max_image (merit L)
    ⟨s,mem_powerset.mpr Subset.rfl⟩
  have ht' := mem_powerset.mp ht
  have hk : N ≤ t.card := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 3^finrank ℚ V)
    apply hs.trans
    apply le_trans (show s.card ≤ merit L s from Nat.le_mul_of_pos_left _ (by positivity))
    exact (hm s (mem_powerset.mpr Subset.rfl)).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Submodule.finrank_le _)))
  refine ⟨t,ht',hk,?_⟩
  intro u hu hs' z hz
  by_contra he
  have hl : zeros t L < zeros u L := by
    refine lt_of_le_not_ge (fun f hf x hx => hf x (hu hx)) ?_
    exact fun hh => he (hh (show z ∈ zeros u L from hz))
  have hd := Submodule.finrank_lt_finrank_of_lt hl
  have hu' := hm u (mem_powerset.mpr (hu.trans ht'))
  have h1 : 3^finrank ℚ (zeros t L) * 3 ≤ 3^finrank ℚ (zeros u L) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hd
  have h2 := (Nat.mul_le_mul_right u.card h1).trans hu'
  unfold merit at h2
  rw [mul_assoc] at h2
  have := le_of_mul_le_mul_left h2 (by positivity)
  omega

abbrev Vec (ι : Type) := ι → ℚ
abbrev Space (ι : Type) (B : ℕ) := ↥(restrictTotalDegree ι ℚ B) × Module.Dual ℚ (Vec ι)

def test (B : ℕ) (v x : Vec ι) : Space ι B →ₗ[ℚ] ℚ where
  toFun := fun z => eval x (z.1.val) + z.2 v
  map_add' := by
    intro a b
    simp
    ring
  map_smul' := by
    intro t a
    simp [smul_eq_mul,MvPolynomial.smul_eq_C_mul]
    ring

variable [Fintype ι]
variable {u : Vec ι → Vec ι} {X Y : Finset (Vec ι)} {p : MvPolynomial ι ℚ}

def Dense (X : Finset (Vec ι)) (u : Vec ι → Vec ι) (B : ℕ) :=
  Rich X (fun x => test B (u x) x)

def loss (ι : Type) [Fintype ι] (B : ℕ) : ℕ := 3 ^ finrank ℚ (Space ι B)

lemma choose_dense (X : Finset (Vec ι)) (u : Vec ι → Vec ι) {N : ℕ}
    (hn : 0 < N) (hs : loss ι B * N ≤ X.card) :
    ∃ Y ⊆ X, N ≤ Y.card ∧ Dense Y u B :=
  thin X _ hn hs

omit [Fintype ι] in
lemma Dense.vanish (h : Dense X u B) (hp : p.totalDegree ≤ B) (hs : Y ⊆ X)
    (hc : X.card ≤ 2*Y.card) (hz : ∀ x ∈ Y, eval x p = 0) :
    ∀ x ∈ X, eval x p = 0 := by
  let P : Space ι B := (⟨p,(mem_restrictTotalDegree _ _ _).mpr hp⟩,0)
  intro x hx
  have ha : ∀ x ∈ Y, test B (u x) x P = 0 := fun t ht => by simp [test,P,hz t ht]
  simpa [test,P] using h Y hs hc P ha x hx

omit [Fintype ι] in
lemma Dense.linear (h : Dense X u B) (l : Module.Dual ℚ (Vec ι))
    (hs : Y ⊆ X) (hc : X.card ≤ 2*Y.card) (hz : ∀ x ∈ Y, l (u x) = 0) :
    ∀ x ∈ X, l (u x) = 0 := by
  let P : Space ι B := (0,l)
  intro x hx
  have ha : ∀ x ∈ Y, test B (u x) x P = 0 := fun t ht => by simp [test,P,hz t ht]
  simpa [test,P] using h Y hs hc P ha x hx

omit [Fintype ι] in
lemma Dense.both (h : Dense X u B) (hp : p.totalDegree ≤ B)
    (l : Module.Dual ℚ (Vec ι)) {a b : Vec ι} (ha : a ∈ X) (hb : b ∈ X)
    (ha' : eval a p ≠ 0) (hb' : l (u b) ≠ 0) :
    ∃ x ∈ X, eval x p ≠ 0 ∧ l (u x) ≠ 0 := by
  by_contra! hno
  have ht : (X.filter fun x => eval x p = 0).card + (X.filter fun x => ¬eval x p = 0).card = X.card :=
    card_filter_add_card_filter_not (s := X) (fun x => eval x p = 0)
  by_cases hm : X.card ≤ 2*(X.filter fun x => eval x p = 0).card
  · exact ha' (h.vanish hp (filter_subset _ X) hm (fun _ hx => (mem_filter.mp hx).2) a ha)
  exact hb' (h.linear l (filter_subset (fun x => ¬eval x p = 0) X)
    (by omega) (fun x hx => hno x (mem_filter.mp hx).1 (mem_filter.mp hx).2) b hb)

omit [Fintype ι] in
lemma Dense.not_isolated (h : Dense X u B) (hp : p.totalDegree ≤ B) (hX : 2 ≤ X.card)
    {a : Vec ι} (ha : a ∈ X) (hz : ∀ x ∈ X, x ≠ a → eval x p = 0) : eval a p = 0 :=
  h.vanish hp (erase_subset a X) (by rw [card_erase_of_mem ha]; omega)
    (fun x hx => hz x (mem_erase.mp hx).2 (mem_erase.mp hx).1) a ha
end
end PolynomialSamples
