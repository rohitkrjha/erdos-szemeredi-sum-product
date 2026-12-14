import SeriesRules

/- Grouping successive coordinates and taking powers. For the converse
a short final block can be bounded using the original integral cost. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter
variable {S X : Type} [Finite X] {H : Book S} {B : Board S X}
    {x : X → ℤ} {p m n : ℕ} {a b u v ρ : ℝ}

lemma Budget.concat (hx : Budget H p ρ (B.pow m) (tpow x m) a u)
    (hy : Budget H p ρ (B.pow n) (tpow x n) b v) :
    Budget H p ρ (B.pow (m+n)) (tpow x (m+n)) (a+b) (u+v) := by
  let f : (Fin (m+n) → X) → (Fin m → X) × (Fin n → X) :=
    fun z => (fun i => z (Fin.castAdd n i), fun i => z (Fin.natAdd m i))
  refine (hx.product hy).pull (f:=f)
    (fun _ _ _ h => ⟨fun i => h (Fin.castAdd _ i),fun i => h (Fin.natAdd _ i)⟩) ?_
  intro z
  rw [tpow,Fin.prod_univ_add]
  rfl

lemma Budget.unroll (hx : Budget H p ρ ((B.pow m).pow n) (tpow (tpow x m) n) a u) :
    Budget H p ρ (B.pow (n*m)) (tpow x (n*m)) a u := by
  let f : (Fin (n*m) → X) → Fin n → Fin m → X :=
    fun z i j => z (finProdFinEquiv (i,j))
  refine hx.pull (f:=f) (fun _ _ _ h i j => h (finProdFinEquiv (i,j))) ?_
  intro z
  rw [tpow,← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
  rfl

lemma Plain.power (hx : Plain H p ρ B x a) (n : ℕ) :
    Plain H p ρ (B.pow n) (tpow x n) (n*a) := by
  induction n with
  | zero =>
    apply Plain.initial
    rw [show tpow x 0 = 1 by ext; simp,H.single]
    simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*a)]
    refine (hx.product ih).pull (f:=peel n X) (fun s z z' => (peel_rel B s z z').mp) ?_
    intro z
    rw [tpow,Fin.prod_univ_succ]
    rfl


lemma Plain.root (hm : 0 < m) (hx : Plain H p ρ (B.pow m) (tpow x m) (m*a)) :
    Plain H p ρ B x a := by
  intro ε he
  obtain ⟨C,_,hc⟩ := hx.all (show 0 < (m:ℝ)*(ε/2) by positivity)
  filter_upwards [big (half_pos he) (C + m*|H.real B x-a|)] with n hn
  let r := n%m
  let k := n/m
  have hk : k*m+r = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n m
  have hh := (hc k).unroll.concat (Budget.plain (H.power_le (H.val_le_real B x) r) p ρ)
  rw [hk] at hh
  have hnk : (k:ℝ)*m+r = n := by exact_mod_cast hk
  have hre : (r:ℝ) * (H.real B x-a) ≤ m * |H.real B x-a| := by
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt n hm).le) (abs_nonneg _))
  refine hh.mono ?_ ?_
  · linarith only [hn,hre,congrArg (fun z : ℝ => z*(a+ε/2)) hnk,
      mul_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r) he.le]
  · rw [← hnk]
    linarith only [mul_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r) he.le,
      show 0 ≤ (k:ℝ)*m*ε by positivity]


end
end Ledger
