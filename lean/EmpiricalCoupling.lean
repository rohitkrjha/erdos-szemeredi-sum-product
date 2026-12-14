import PriceMeans

/- A maximizing permutation matches the common part of two empirical distributions. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S I J R : Type} {p : Tariff S} {q : Tariff R} {n m : ℕ}
variable [Fintype J]

theorem overlap (x y : J → R) : ∃ e : Equiv.Perm J, ∀ i j,
    x i ≠ y (e i) → x j ≠ y (e j) → x i ≠ y (e j) := by
  let M (e : Equiv.Perm J) := Finset.univ.filter fun i => x i = y (e i)
  obtain ⟨e,_,h⟩ := Finset.exists_max_image Finset.univ (fun e => (M e).card)
    Finset.univ_nonempty
  refine ⟨e,fun i j m n t => ?_⟩
  let d := (Equiv.swap i j).trans e
  have k : M e ⊆ M d := by
    intro l hl
    have a := (Finset.mem_filter.mp hl).2
    have b : l ≠ i := fun b => m (b ▸ a)
    have c : l ≠ j := fun c => n (c ▸ a)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only
      [d,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne b c] using a⟩
  have a : i ∈ M d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [d,t]⟩
  exact m (Finset.mem_filter.mp ((Finset.eq_of_subset_of_card_le k (h d (Finset.mem_univ d))).ge a)).2

theorem dual_match {r : Tariff (J → S)} (h : Bary p J r)
    (f : R → S) (x y : J → R) (o : S) :
    ∃ φ : R → ℝ, (∀ z, |φ z| = p.gap (f z) o) ∧
      Fintype.card J * r.gap (f ∘ x) (f ∘ y) ≤ ∑ i, φ (x i) - ∑ i, φ (y i) := by
  obtain ⟨e,u⟩ := overlap x y
  let T (z : R) := ∃ i, z = x i ∧ x i ≠ y (e i)
  let φ (z : R) := if T z then p.gap (f z) o else -p.gap (f z) o
  refine ⟨φ,fun z => ?_,(h.matched _ _ e).trans ?_⟩
  · simp only [φ]
    split <;> simp [abs_of_nonneg (p.gap_pos _ _)]
  rw [← Equiv.sum_comp e (fun i => φ (y i)),← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Function.comp_apply]
  by_cases g : x i = y (e i)
  · simp [g]
  have l : T (x i) := ⟨i,rfl,g⟩
  have m : ¬T (y (e i)) := by
    rintro ⟨j,h',n⟩
    exact u j i n g h'.symm
  simpa only [φ,l,m,↓reduceIte,sub_neg_eq_add,p.gap_swap o _] using
    p.gap_triangle (f (x i)) o (f (y (e i)))


end
end Ledger
