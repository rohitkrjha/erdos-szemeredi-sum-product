import SeriesAddition
import ComparisonFromPrices

/- Commutative word products with the same count vector agree. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S X Y I J : Type} [Finite X] {P : Board S X} {f : X → ℤ}
    {v : I → X → ℤ} {A B : Menu S} {n : ℕ}

def histogram (t : Fin n → I) (j : I) : Fin (n+1) :=
  ⟨(Finset.univ.filter (fun i => t i = j)).card, Nat.lt_succ_of_le
    ((Finset.card_filter_le ..).trans_eq (by simp))⟩

lemma word_product {M : Type*} [CommMonoid M] [Fintype I]
    (p : I → M) (t : Fin n → I) :
    ∏ i, p (t i) = ∏ j, p j ^ (histogram t j).val := by
  rw [← Finset.prod_fiberwise' Finset.univ t p]
  exact Finset.prod_congr rfl fun j _ => Finset.prod_const _

lemma same_histogram {M : Type*} [CommMonoid M] [Fintype I]
    (p : I → M) {t w : Fin n → I} (h : histogram t = histogram w) :
    ∏ i, p (t i) = ∏ i, p (w i) := by rw [word_product,word_product p w,h]

lemma Menu.choices {p : I → Tile S} (hp : ∀ i, p i ∈ A.val) (t : Fin n → I) :
    ∏ i, p (t i) ∈ (A^n).val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ,pow_succ']
    exact mem_mul.mpr ⟨_,hp _,_,ih (fun i => t i.succ),rfl⟩

lemma Menu.subexp {δ : ℝ} (hd : 0 < δ) (r : ℕ) (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ ((n:ℝ)+1)^r ≤ exp (δ*n) := by
  obtain ⟨n,h,hg⟩ := ((Filter.eventually_gt_atTop (0:ℕ)).and
    (many_counts (show 0 < δ/r by positivity))).exists
  refine ⟨n,h,(pow_le_pow_left₀ (by positivity) hg r).trans_eq ?_⟩
  rw [← Real.exp_nat_mul]
  congr 1
  have : (r:ℝ) ≠ 0 := by positivity
  field_simp

end
end Ledger
