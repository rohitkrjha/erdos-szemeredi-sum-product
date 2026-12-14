import BoardKernel
import IntegralSize

/- Only integer inputs are needed. Prices of zero arrays use the bottom
value. Nonzero integral multiples have identical prices. -/
set_option autoImplicit false
set_option maxHeartbeats 710000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

/-- The algebraic part of the rational comparison. -/
structure Book (S : Type) where
  width : Finset S → ℝ
  positive (D : Finset S) : 0 ≤ width D
  val {X : Type} [Finite X] (B : Board S X) (x : X → ℤ) : WithBot ℝ
  dead {X : Type} [Finite X] (B : Board S X) (x : X → ℤ) : val B x = ⊥ ↔ x = 0
  live {X : Type} [Finite X] (B : Board S X) {x : X → ℤ} (h : x ≠ 0) : 0 ≤ val B x
  scale {X : Type} [Finite X] (B : Board S X) (x : X → ℤ)
    {c : ℤ} (hc : c ≠ 0) : val B (c • x) = val B x
  contract {X Y : Type} [Finite X] [Finite Y] {B : Board S X} {C : Board S Y}
    {x : X → ℤ} {y : Y → ℤ} (h : B.Res x C y) : val C y ≤ val B x
  pair {X Y : Type} [Finite X] [Finite Y] (B : Board S X) (C : Board S Y)
    (x : X → ℤ) (y : Y → ℤ) :
    val (B.prod C) (tmul x y) = val B x + val C y
  single {X : Type} [Finite X] [Subsingleton X] [Nonempty X] (B : Board S X) :
    val B 1 = 0
  total {X : Type} [Finite X] {B : Board S X} {D : Finset S} (hD : D.Nonempty)
    (hs : B.supp ⊆ D) {I : Type} (A : Finset I) (v : I → X → ℤ) {b : ℝ}
    (h : ∀ i ∈ A, val B (v i) ≤ ↑b) :
    val B (∑ i ∈ A, v i) ≤ ↑(b + width D * log A.card)

namespace Book
variable {S X Y I : Type} [Finite X] [Finite Y] (H : Book S)
variable {B : Board S X} {C : Board S Y} {x : X → ℤ} {y : Y → ℤ}
    {a b : ℝ} {D : Finset S}

@[simp] lemma zero (B : Board S X) : H.val B 0 = ⊥ := (H.dead ..).mpr rfl
@[simp] lemma neg (B : Board S X) (x : X → ℤ) : H.val B (-x) = H.val B x := by
  simpa using H.scale B x (show (-1:ℤ) ≠ 0 by decide)

lemma val_le_of_pull {f : Y → X} (hf : C.Local B f) (h : ∀ z, y z = x (f z)) :
    H.val C y ≤ H.val B x := by
  rw [show y = fun z => x (f z) from funext h]
  exact H.contract (Board.res_pull x hf)

lemma val_eq {e : Y ≃ X} (he : ∀ s u v, C.rel s u v ↔ B.rel s (e u) (e v))
    (hx : ∀ z, y z = x (e z)) : H.val C y = H.val B x := by
  refine le_antisymm (H.val_le_of_pull (f:=e) (fun s u v => (he s u v).mp) hx)
    (H.val_le_of_pull (f:=e.symm) ?_ ?_)
  · intro s u v h
    exact (he s _ _).mpr (by simpa)
  intro z
  simp [hx]

lemma product (ha : H.val B x ≤ ↑a) (hb : H.val C y ≤ ↑b) :
    H.val (B.prod C) (tmul x y) ≤ ↑(a+b) := by
  rw [H.pair,WithBot.coe_add]
  exact add_le_add ha hb

lemma sum (hD : D.Nonempty) (hs : B.supp ⊆ D) {A : Finset I} {v : I → X → ℤ}
    (hv : ∀ i ∈ A, H.val B (v i) ≤ ↑a) (hc : log A.card ≤ b) :
    H.val B (∑ i ∈ A, v i) ≤ ↑(a + H.width D * b) :=
  (H.total hD hs A v hv).trans (WithBot.coe_le_coe.mpr
    (add_le_add_right (mul_le_mul_of_nonneg_left hc (H.positive D)) _))

def toll (D : Finset S) : ℝ := H.width D * log 2

lemma toll_nn (D : Finset S) : 0 ≤ H.toll D :=
  mul_nonneg (H.positive D) (Real.log_nonneg (by norm_num))

lemma add {z : X → ℤ} (hD : D.Nonempty) (hs : B.supp ⊆ D) (hx : H.val B x ≤ ↑a)
    (hz : H.val B z ≤ ↑a) : H.val B (x+z) ≤ ↑(a + H.toll D) := by
  have h := H.total hD hs Finset.univ (fun i : Bool => if i then z else x)
    (b:=a) (by rintro (_|_) _; exact hx; exact hz)
  simpa [Fintype.sum_bool,toll,add_comm] using h

def real (B : Board S X) (x : X → ℤ) := (H.val B x).unbotD 0

lemma val_eq_real (B : Board S X) (hx : x ≠ 0) : H.val B x = ↑(H.real B x) := by
  unfold real
  have hh := (H.dead B x).not.mpr hx
  cases hv : H.val B x with
  | bot => exact (hh hv).elim
  | coe r => rfl

lemma real_nonneg (B : Board S X) (x : X → ℤ) : 0 ≤ H.real B x := by
  by_cases h : x = 0
  · simp [real,h]
  have ha := H.live B h
  rw [H.val_eq_real B h,← WithBot.coe_zero,WithBot.coe_le_coe] at ha
  exact ha

lemma val_le_real (B : Board S X) (x : X → ℤ) : H.val B x ≤ ↑(H.real B x) := by
  by_cases h : x = 0
  · simp [h]
  exact (H.val_eq_real B h).le

end Book

end
end Ledger
