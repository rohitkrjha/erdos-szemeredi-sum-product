import MaximumPrice
import TensorWordTiles

/- Extend prices to arbitrary integer tables by giving the zero table bottom value. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Tariff
noncomputable section
open Classical
open Real (log exp)

open Menu
open scoped Pointwise
variable {S R T X Y I J : Type} {A B : Menu S} {x y : Tile S}
    {U V : Pack S} {a b c : ℝ}

variable (p : Tariff S) [Finite X] [Finite Y]
    {P : Board S X} {Q : Board S Y} {f : X → ℤ} {g : Y → ℤ}

def val (P : Board S X) (f : X → ℤ) : WithBot ℝ :=
  if h : f = 0 then ⊥ else ↑(p.cost (Pack.letter P h))

@[simp] lemma dead (P : Board S X) : p.val P 0 = ⊥ := by simp [val]

lemma live (P : Board S X) (h : f ≠ 0) :
    p.val P f = ↑(p.cost (Pack.letter P h)) := by simp [val,h]

lemma known (U : Pack S) : p.val U.B U.x = ↑(p.cost U) := p.live U.B U.live

lemma bottom (P : Board S X) (f : X → ℤ) : p.val P f = ⊥ ↔ f = 0 := by
  by_cases h : f = 0
  · simp [h]
  simp [p.live P h,h]

lemma product (P : Board S X) (Q : Board S Y) (f : X → ℤ) (g : Y → ℤ) :
    p.val (P.prod Q) (tmul f g) = p.val P f + p.val Q g := by
  by_cases h : f = 0
  · rw [h,show tmul (0 : X → ℤ) g = 0 by ext;simp];simp
  by_cases k : g = 0
  · rw [k,show tmul f (0 : Y → ℤ) = 0 by ext;simp];simp
  rw [p.live P h,p.live Q k,← WithBot.coe_add,← p.cost_mul]
  exact p.known ((Pack.letter P h).pair (Pack.letter Q k))

lemma scalar (P : Board S X) (f : X → ℤ) {c : ℤ} (hc : c ≠ 0) :
    p.val P (c • f) = p.val P f := by
  by_cases h : f = 0
  · simp [h]
  have k : c • f ≠ 0 := smul_ne_zero hc h
  let W := Pack.letter P h
  let Z := Pack.letter P k
  have e : Z.rat = fun i => (c:ℚ) * W.rat i := funext (fun i => Int.cast_mul _ _)
  have g : W.rat = fun i => (c:ℚ)⁻¹ * Z.rat i := by
    ext i
    rw [e,inv_mul_cancel_left₀ (Int.cast_ne_zero.mpr hc)]
  have t {M N : Pack S} (l : Built (just (Tile.make M)) N.B N.rat) :
      p.cost N ≤ p.cost M := p.given (Built.pack.mp l)
  rw [p.live _ k,p.live _ h]
  rw [WithBot.coe_eq_coe]
  apply le_antisymm
  · apply t (M:=W) (N:=Z)
    rw [e]
    exact (Built.pack.mpr (gives_just.mpr (le_refl (Tile.make W)))).scale _
  apply t (M:=Z) (N:=W)
  rw [g]
  exact (Built.pack.mpr (gives_just.mpr (le_refl (Tile.make Z)))).scale _

lemma contract (k : P.Res f Q g) : p.val Q g ≤ p.val P f := by
  by_cases h : g = 0
  · simp [h]
  by_cases l : f = 0
  · obtain ⟨w,_,hw⟩ := k
    exact (h (funext fun i => (hw i).trans (by simp [l]))).elim
  rw [p.live _ h,p.live _ l]
  exact WithBot.coe_le_coe.mpr (p.takes (U:=Pack.letter Q h) (V:=Pack.letter P l)
    (k.hom (Int.castRingHom ℚ)))

end
end Ledger.Tariff
