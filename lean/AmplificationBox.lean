import AnchoredCost

/- Choose one macroscopic side length working at every subsequent resolution. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Smooth.Net
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}
variable {d : Net p T} {q : Tariff Grid} {R : ℝ}
variable {w : Tariff (Toss m (r*m) → Grid)}
    (h : Bary q (Toss m (r*m)) w)
    (hr : d.Wide r) (hm : 0 < m) (e : d.Chart q m R)

def zone (d : Net p T) (r H : ℕ) := 2*H + (d.M + 4*r)

lemma zone_pos (d : Net p T) (r H : ℕ) : 0 < d.zone r H := by
  have := d.positive
  unfold zone
  positivity

def Enough (d : Net p T) (r H : ℕ) : Prop := 0 < H ∧ ∀ m : ℕ, 0 < m → ∀ q : Tariff Grid,
    d.Chart q m (d.zone r H * m) →
    (H:ℝ)^2 * (p.cost T - 2) * m ≤ Work q d.v (H*m) T

include hr in
theorem choose_side : ∃ H, d.Enough r H := by
  obtain ⟨z,hz⟩ := exists_nat_gt (max (r:ℝ) (8*r*p.cost T + 2*d.C*d.loss r))
  have sz := (le_max_left _ _).trans hz.le
  have us : 0 < z := by
    have s : r ≤ z := by exact_mod_cast sz
    exact hr.1.trans_le s
  have h := (le_max_right _ _).trans hz.le
  have c : ((z:ℝ) + r + r)^2 * (p.cost T - 2) + 2*d.C*z*d.loss r ≤
      (z:ℝ)^2 * (p.cost T - 1) := by
    have a := mul_nonneg (p.cost_pos T) (mul_nonneg (Nat.cast_nonneg r) (sub_nonneg.mpr sz))
    nlinarith only [a,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg z),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) z) (Nat.cast_nonneg r),sq_nonneg (r:ℝ)]
  refine ⟨z+r+r,by omega,?_⟩
  intro m hm q e
  have l : 2*((z*m:ℕ):ℝ) + d.rim m r ≤ d.zone r (z+r+r)*m := by
    unfold zone rim
    push_cast
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (Nat.cast_nonneg m)]
  have y := e.lower hr hm l
  rw [Nat.add_mul,Nat.add_mul]
  push_cast at y ⊢
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (m:ℝ))).mp
  linarith only [y,mul_le_mul_of_nonneg_right c (sq_nonneg (m:ℝ))]


end
end Ledger.Smooth.Net
