import BoardStockBounds

/- Select a single label at which inserting one more layer costs
at most the reciprocal of the required word length. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace StationaryStack
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement ProbeLists StockBounds

omit F in
lemma slow (f : ℕ → ℝ) {m N : ℕ} {a b : ℝ} (hm : 0 < m) (hn : 0 < N)
    (h : (b-a)*m+1 < N) (h₁ : a ≤ f 1) (h₂ : f N ≤ b) :
    ∃ i : Fin N, 0 < i.val ∧ f (i.val+1) ≤ f i.val + 1 / (m:ℝ) := by
  by_contra! hx
  have hp : 0 < (m:ℝ) := by positivity
  have up : ∀ j : ℕ, 0 < j → j ≤ N → a*m+j-1 ≤ f j*m := by
    intro j
    induction j with
    | zero => intro h;omega
    | succ j ih =>
      intro _ hj
      by_cases hj' : j = 0
      · subst j
        simpa using mul_le_mul_of_nonneg_right h₁ hp.le
      have q := hx ⟨j,by omega⟩ (Nat.pos_of_ne_zero hj')
      change f j + 1/(m:ℝ) < f (j+1) at q
      have p := mul_lt_mul_of_pos_right q hp
      rw [add_mul,div_mul_cancel₀ _ hp.ne'] at p
      rw [Nat.cast_succ]
      linarith only [p,ih (Nat.pos_of_ne_zero hj') (by omega)]
  linarith only [up N hn le_rfl,h,mul_le_mul_of_nonneg_right h₂ hp.le]

lemma real_of_lower {X : Type} [Finite X] (L : Board Plane X)
    {T : X → ℚ} {a : ℝ} (h : ↑a ≤ charges.qval L T) :
    T ≠ 0 ∧ a ≤ charges.qreal L T :=
  by
    have hn : T ≠ 0 := by intro e; simp [e] at h
    rw [charges.qval_eq _ hn,WithBot.coe_le_coe] at h
    exact ⟨hn,h⟩
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ Z β Λ v)
variable {g t : ℝ} {m : ℕ}
def cost (g t : ℝ) (s : ℕ) :=
  charges.qreal (disp d g t) (Int.cast ∘ old d s)
lemma at_step (hg : 1 ≤ g) (hz : 0 < ζ) (hb : 0 ≤ β)
    (hm : 0 < m) (hN : 0 < N)
    (hl : (dist (M t) (T g) * n + debit d g t)*m + 1 < N) :
    ∃ i : Fin N, 0 < i.val ∧
      level d g t - debit d g t ≤ cost d g t i.val ∧
      cost d g t i.val ≤ level d g t + dist (M t) (T g)*n ∧
      charges.qval (disp d g t) (Int.cast ∘ old d (i.val+1)) ≤
        ↑(cost d g t i.val + 1/(m:ℝ)) := by
  have hi (s : ℕ) (hs : 0 < s) := real_of_lower _ (low_old d t hg hz hb hN hs)
  have high (s : ℕ) (hs : 0 < s) :
      cost d g t s ≤ level d g t + dist (M t) (T g)*n := by
    have hx := top d t g s
    rw [charges.qval_eq _ (hi s hs).1] at hx
    exact WithBot.coe_le_coe.mp hx
  obtain ⟨i,hi',hc⟩ := slow (cost d g t) hm hN
    (by linarith only [hl]) (hi 1 one_pos).2 (high N hN)
  exact ⟨i,hi',(hi _ hi').2,high _ hi',(charges.qval_eq _ (hi _ (Nat.succ_pos i.val)).1).le.trans (WithBot.coe_le_coe.mpr hc)⟩

end
end StationaryStack
