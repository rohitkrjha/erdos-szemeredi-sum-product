import PricePenalty

/- A product of finitely many nonnegative penalties, exactly zero at the reference price. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
open scoped Pointwise
variable {S : Type} {p q : Tariff S} {C D U X Y : Menu S} {c t δ : ℝ} {V : Tariff S → Prop}

lemma total_menu {I : Type*} (p : Tariff S) (K : Finset I) (f : I → Menu S) :
    p (∏ i ∈ K, f i) = ∑ i ∈ K, p (f i) := by
  induction K using Finset.induction_on with
  | empty => simp
  | insert i U h k => rw [Finset.prod_insert h,Finset.sum_insert h,p.times,k]

lemma penalty (hu : 0 < p U) (h : ∀ᶠ q in around p, V q) (c : ℝ) :
    ∃ M N : Menu S, p M = p N ∧ (∀ q : Tariff S, q N ≤ q M) ∧
      ∀ q : Tariff S, q U = p U → q M ≤ q N + c → V q := by
  obtain ⟨D,δ,hd,hD⟩ := finite_window h
  choose M N e b f using penalty_one hu hd c
  refine ⟨∏ X ∈ D, M X,∏ X ∈ D, N X,?_,?_,?_⟩
  · simp only [total_menu p,e]
  · intro q
    rw [total_menu q,total_menu q]
    exact Finset.sum_le_sum fun _ _ => b _ _
  intro q u k
  rw [total_menu q,total_menu q] at k
  apply hD
  intro X hx
  apply f X q u
  have t := Finset.single_le_sum (s:=D) (f:=fun Y => q (M Y)-q (N Y))
    (fun y _ => sub_nonneg.mpr (b y q)) hx
  rw [Finset.sum_sub_distrib] at t
  linarith only [k,t]

lemma choose_rates {s : ℝ} (hs : 0 < s) (ht : 1 ≤ t) :
    ∃ k n : ℕ, 0 < k ∧ (n+1:ℝ)*s ≤ k*t ∧ k*(t-2) ≤ n*s := by
  obtain ⟨k,hk⟩ := exists_nat_gt s
  let z := (k:ℝ)*(t-1)/s
  have b : 0 ≤ z := div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ht)) hs.le
  have u := (le_div_iff₀ hs).mp (Nat.floor_le b)
  have l := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one z)
  refine ⟨k,⌊z⌋₊,by exact_mod_cast (hs.trans hk),?_,?_⟩
  · linarith only [u,hk]
  linarith only [l,hk]


end
end Ledger
