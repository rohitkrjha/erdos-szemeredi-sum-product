import BoardReadLists
import BoardStackUpper

/- Reflection across the horizontal axis and joint convexity
give a lower estimate. The loss contains only alphabet sizes. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
namespace StackLower
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]
open ListArrays Placement FourSites UniformLists

variable {X D Y Q W U K : Type} [Finite X] [Fintype D] [Fintype Y]
  {g t : ℝ} {x : D → X} {y : D → Y}

lemma reflection (Z : Tile X D Y → ℚ) :
    charges.qreal (board g 0 X D Y) Z ≤
      (charges.qreal (board g t X D Y) Z + charges.qreal (board g (-t) X D Y) Z)/2 := by
  have h1 : center (L t) (L (-t)) = L 0 := by unfold center L pt; module
  have h2 : center (M t) (M (-t)) = M 0 := by unfold center M pt; module
  have h3 : center A A = A := by unfold center; module
  let D₀ := pads g t ∪ pads g (-t)
  have h : (Board.atom (T g) Y).supp ⊆ D₀ :=
    (Board.supp_atom ..).trans (Set.singleton_subset_iff.mpr (by simp [D₀]))
  have w := (Walk.fixed h).push (I:=D) (a:=M t) (b:=M (-t))
    (by simp [D₀]) (by simp [D₀]) (by simp [h2,D₀])
  have u := w.push (I:=D) (a:=L t) (b:=L (-t))
    (by simp [D₀]) (by simp [D₀]) (by simp [h1,D₀])
  have z := u.push (I:=X) (a:=A) (b:=A)
    (by simp [D₀]) (by simp [D₀]) (by simp [D₀])
  rw [h1,h2,h3] at z
  exact Tested.qmid ready.test ready.geom z Z

def loss (g t : ℝ) (X Y : Type) :=
  (dist A (L t) + dist A (L (-t)) - 2) * log (Nat.card X) +
  (dist (M t) (T g) + dist (M (-t)) (T g) - 2*g) * log (Nat.card Y)

lemma cost_change (hg : 1 ≤ g) (t : ℝ) (X D Y : Type) :
    baseCost g t X D Y + baseCost g (-t) X D Y ≤
      2 * baseCost g 0 X D Y + loss g t X Y := by
  simp only [baseCost,loss,AL₀,MT₀ hg]
  exact le_of_eq (by ring)

variable [Nonempty X] [Nonempty Y] [Nonempty D] [DecidableEq D]

lemma single (hg : 1 ≤ g) (t : ℝ)
    (hx : Uniform x) (hy : Uniform y) {R C : Matrix D D ℚ} (hr : C*R = 1) :
    ↑(baseCost g t X D Y - loss g t X Y) ≤ charges.qval (board g t X D Y) (tile x y R) := by
  have h := ReadLists.flat hg hx hy hr
  have hn : tile x y R ≠ 0 := by intro e;simp [e] at h
  have hu := StackUpper.single x y g (-t) R
  rw [charges.qval_eq _ hn,WithBot.coe_le_coe] at h hu ⊢
  linarith only [h,hu,reflection (g:=g) (t:=t) (tile x y R),cost_change hg t X D Y]

variable [Finite Q] [Fintype U] [Finite W] [Nonempty W] [DecidableEq W]

lemma bound (hg : 1 ≤ g) (t : ℝ)
    (hx : Uniform x) (hy : Uniform y) {R : Q → Matrix D D ℚ} {S : Q → Matrix U W ℚ}
    (i : Q) {C : Matrix D D ℚ} {E : Matrix W U ℚ} (hr : C * R i = 1) (hs : E * S i = 1) :
    ↑(floorCost g t X D Y W - loss g t X Y) ≤
      charges.qval (layout g t X D Y Q W U) (pile x y R S) := by
  refine le_trans ?_ (charges.qcontract (ReadColumns.take g t i hs))
  rw [charges.qpair,charges.qwire,ready.geom.segment,floorCost,add_sub_right_comm,WithBot.coe_add]
  exact add_le_add (single hg t hx hy hr) le_rfl

end
end StackLower
