import PrimaryControl
import TwoBranches

/- Chapter 7. Two branches suffice for any sufficiently repeated letter. The loss on the correction and the saving in the principal exponent are both charged to its full length. -/
set_option autoImplicit false
set_option maxHeartbeats 1930000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable [Fintype X] {f : X → ℤ} {V : Pack S} {K B δ : ℝ} {m : ℕ}

lemma Block.long (M : Block g C w n l K P f V) {E : ℝ}
    (hw : 0 < w) (hk : 1 ≤ K) (he : 0 ≤ E) (hl : B*n ≤ E*l)
    (h : Errors d l m E δ) (hs : δ*M.D.card ≤ 1)
    (hj : (d:ℝ)*Fintype.card M.L.J ≤ exp l) (ht : Terms M.L.J r)
    (hr : 2 ≤ exp r) (hc : ((1+(d+1)^M.D.card:ℕ):ℝ) ≤ exp r) :
    ∃ H, Rated H C (tax g) ∧ ∃ b,
      Model H d w g.γ K B n (Tile.make V) b r 0 := by
  let _ := Fintype.ofFinite V.X
  obtain ⟨a,t,v,k⟩ := M.rounded h hw hs hj
  obtain ⟨u,z⟩ := M.primary v he hl
  let U := realMap a m M.D
  let T : Fin (d+1) → X × V.X → ℝ := fun _ => M.raw
  have gT : RingMap T := RingMap.const d (intMap M.v M.D)
  have gU : RingMap U := RingMap.lifted a m M.D
  refine M.pair hr (fun j => act f (U j)) (fun j => act f ((T-U) j)) ?_ ?_ ?_
  · intro y
    rw [Pi.sub_apply,act_sub]
    dsimp only [T]; ring
  · refine M.L.branch M.positive M.even ht gU u ?_ ?_
    · intro j
      rw [Nat.cast_zero,mul_zero,add_zero,add_zero]
      exact k j
    intro j
    exact ⟨_,(Nat.cast_le.mpr (Nat.le_add_left ..)).trans hc,Kernels.lifted t m M.D j.succ⟩
  refine M.L.branch M.positive M.even ht (gT.sub gU) z ?_ ?_
  · intro j
    rw [add_zero]
    refine (M.crude hw).sub ((k j).raise ?_)
    have e : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast M.positive
    nlinarith
  exact fun j => ⟨_,hc,(Kernels.orig M.loc M.D).sub (Kernels.lifted t m M.D j.succ)⟩

end Ledger.Lift

end

