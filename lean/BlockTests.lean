import BlockMaps

/- Tensor products of coefficient tests. A sum of local
apertures controls the order tested on the whole polynomial. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace BlockTests
noncomputable section
open Classical Finset MvPolynomial SignedWeights BlockPolynomials BlockMaps
open Finsupp (weight)

variable {J α β K : Type} [Fintype J] [Fintype α] [Fintype β] [Field K]
  {V : Finset (α →₀ ℕ)} {w : β → ℤ} {N : ℤ}

def test (v : J → ↥V → K) : MvPolynomial (J × α) K →ₗ[K] K where
  toFun f := ∑ x : J → ↥V, f.coeff (index x) * ∏ j, v j (x j)
  map_add' f g := by simp [add_mul,sum_add_distrib]
  map_smul' c f := by simp [smul_eq_mul,mul_sum,mul_assoc]

def atomAt (K : Type) [Field K] (b : J → ↥V) := monomial (index b) (1:K)

lemma on_atom (v : J → ↥V → K) (b : J → ↥V) :
    test v (atomAt K b) = ∏ j, v j (b j) := by
  change ∑ x : J → ↥V, (monomial (index b) (1:K)).coeff (index x) * _ = _
  rw [sum_eq_single_of_mem b (mem_univ _),coeff_monomial,ite_eq_left rfl,one_mul]
  intro y _ hy
  rw [coeff_monomial,ite_eq_right (fun h => hy (index_injective h.symm)),zero_mul]

lemma on_C (v : J → ↥V → K) (f : MvPolynomial (J × α) K) (c : K) :
    test v (C c * f) = c * test v f := by
  rw [← smul_eq_C_mul,map_smul,smul_eq_mul]

def Localized (w : β → ℤ) (r : ℤ) (u : Hom α β K) (v : ↥V → K) :=
  ∃ (B : Finset (β →₀ ℕ)) (c : ↥B → K),
    (∀ y : ↥B, weight w y.val ≤ r) ∧ ∀ x : ↥V,
      v x = ∑ y : ↥B, c y * (u (monomial x.val 1)).coeff y.val

def ZeroThrough (w : β → ℤ) (N : ℤ) (f : MvPolynomial (J × β) K) :=
  Bound (fun i => -totalWeight J w i) (-N-1) f

lemma vanish {f : MvPolynomial (J × β) K} (h : ZeroThrough w N f)
    (x : J → β →₀ ℕ) (hx : ∑ j, weight w (x j) ≤ N) : f.coeff (merge x) = 0 := by
  by_contra hn
  have hh := h _ (mem_support_iff.mpr hn)
  have he : weight (fun i => -totalWeight J w i) (merge x) = -∑ j, weight w (x j) := by
    simpa [all_weights,part_merge] using stat_mul (totalWeight J w) (merge x) (-1)
  rw [he] at hh
  omega

theorem kill {u : J → Hom α β K} {r : J → ℤ} {v : J → ↥V → K}
    {f : MvPolynomial (J × α) K} (h : ∀ j, Localized w (r j) (u j) (v j))
    (hr : ∑ j, r j ≤ N) (hf : Shaped V f) (hz : ZeroThrough w N (change u f)) :
    test v f = 0 := by
  choose B c hB hv using h
  let T := ∀ j, ↥(B j)
  let a := fun j (x : ↥V) (y : ↥(B j)) => (u j (monomial x.val 1)).coeff y.val
  have he (x : J → ↥V) : ∏ j, v j (x j) =
      ∑ y : T, (∏ j, c j (y j)) * (∏ j, a j (x j) (y j)) := by
    simp_rw [hv]
    rw [Fintype.prod_sum]
    exact sum_congr rfl (fun y _ => prod_mul_distrib)
  change ∑ x : J → ↥V, f.coeff (index x) * ∏ j, v j (x j) = 0
  simp_rw [he,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro y _
  have ht := vanish hz (fun j => (y j).val)
    ((sum_le_sum (fun j _ => hB j (y j))).trans hr)
  rw [BlockMaps.coefficients u hf] at ht
  refine Eq.trans ?_ (show (∏ j, c j (y j)) * _ = 0 from
    (congrArg ((∏ j, c j (y j)) * ·) ht).trans (mul_zero _))
  rw [mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _

end
end BlockTests
