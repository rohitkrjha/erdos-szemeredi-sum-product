import SubstituteTables

/- Simulations compose. Output dictionaries absorb all local maps before the error estimate is made. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

open Dyad
variable {X Y : Type} [Finite X] [Finite Y] {P : Board S X} {Q : Board S Y}
    {f : X → ℤ} {g : Y → ℤ} {a b c d : ℕ} {r s : ℝ}

open Filter

def Run (D E : Finset (ℕ × Tile S)) (n a b : ℕ) (r : ℝ) :=
  ∀ (X : Type) [Finite X] (P : Board S X) (f : X → ℤ),
    Outputs D n P f → Approx E n P f a b r

def Sim (A B : Menu S) : Prop :=
  ∀ D, Valid D A → ∀ ε : ℝ, 0 < ε → ∀ a : ℕ,
  ∃ E, Valid E B ∧ ∃ b : ℕ, ∀ᶠ n : ℕ in atTop, Run D E n (a*n) (b*n) (exp (ε*n))

lemma Sim.basic (h : Menu.Refines A B) : Sim A B := by
  intro D hd ε he a
  refine ⟨D,hd.up h,0,Eventually.of_forall fun n X _ P f t => ?_⟩
  exact Approx.unit t _ _ (Real.one_le_exp (by positivity))

lemma run_of_packs (hr : 1 ≤ r)
    (h : ∀ U : Pack S, Word D n (Tile.make U) → Approx E n U.B U.x a b r) :
    Run D E n a b r := by
  intro X _ P x hx
  by_cases k : x = 0
  · rw [k]
    exact Approx.zero _ _ _ _ _ hr
  exact h ⟨X,P,x,k⟩ (hx k)

lemma Sim.trans {C : Menu S} (h : Sim A B) (k : Sim B C) : Sim A C := by
  intro D hd ε he a
  let δ := min (ε/2) (log 2)
  have hδ : 0 < δ := lt_min (half_pos he) (Real.log_pos (by norm_num))
  obtain ⟨E,hE,b,hb⟩ := h D hd δ hδ (a+1)
  obtain ⟨F,hF,c,hc⟩ := k E hE δ hδ (a+1+1+b)
  refine ⟨F,hF,b+c,?_⟩
  filter_upwards [hb,hc,eventually_ge_atTop 1] with n hn hm hp
  intro X _ Q g hg
  have h₁ : a*n+1 ≤ (a+1)*n := by rw [Nat.succ_mul];omega
  have h₂ : a*n+1+n+b*n ≤ (a+1+1+b)*n := by
    rw [Nat.add_mul,Nat.succ_mul,Nat.succ_mul]
    omega
  have t : exp (δ*n) ≤ box n := by
    rw [← Dyad.expo]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity))
  have l := (hn X Q g hg).weaken (Finset.Subset.refl E) h₁ le_rfl le_rfl
  have u := l.sub (s:=exp (δ*n)) (c:=c*n) t (Real.exp_pos _).le (fun y ky =>
    (hm _ Q y ky).weaken (Finset.Subset.refl F) h₂ le_rfl le_rfl)
  rw [Nat.add_mul]
  refine u.weaken (Finset.Subset.refl F) le_rfl le_rfl ?_
  rw [← Real.exp_add,← add_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by
    linarith only [show δ ≤ ε/2 from min_le_left ..]) (by positivity))


end
end Ledger
