import BoardTestBalance

/- A single residue calculation is enough. The chosen prime
has two polynomial cardinality bounds and one lower estimate
on a fixed integral array. -/
set_option autoImplicit false
set_option maxHeartbeats 1240000
namespace SinglePacket
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement LocalStack ProbeLists
open DecodedAction ArrayBudget TestBalance
open WordComparison (tax send)
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ ζ β Λ v)
variable {p : ℕ} [Fact p.Prime]
    (w : PacketWitness.Witness _ _ _ _ _ p d.S none d.R d.left d.right a k l r
      (DyadicPlan.unitSize r h) β)
variable {g t : ℝ} {m : ℕ} (s : ArrayBudget.Valid M₀ a k l r h n N m ζ β g t)
variable (u : Data d g t m) {ω : ℝ} {e : ℕ}

include s in
theorem collision (hz : 0 < ζ) (hb : 0 ≤ β)
    (ht : 2*t ≤ ω) (hw : width (pads g t) ≤ ω)
    (hn : Nat.card (PacketVolume.Rect d w) ≤ p^e)
    (hx : Nat.card (PacketVolume.Trial d m) * Nat.card (DecodedAction.Small d w)^2 ≤ p^e)
    (hh : ∀ a : ℝ, Tight charges p (temp ω e) (withinSet (pads g t))
      (arena d g t m) (goal d u.i m) a →
      charges.real (arena d g t m) (goal d u.i m) ≤ a+1) : False := by
  have : NeZero m := ⟨s.step.ne'⟩
  obtain ⟨Δ,ho,hi⟩ := decoded d w u.i hb
  have her := DiscrepancyBound.one d w s ht hn Δ
  have hf := her (prior d u.i.val)
  have he := her (attach d u.i (d.S u.i none))
  rw [← ho] at hf
  rw [← hi] at he
  have u0 := u.plain
  have u1 := u.word m s.step (by omega)
  have u2 := u.word (m+1) (Nat.succ_pos m) le_rfl
  rw [charges.qval_int] at u0 u1 u2
  have huv := (Lift.power m (Lift.reduce (ρ:=temp ω e) (F:=withinSet (pads g t)) (p:=p) u0)).mono
    (le_add_of_nonneg_right (buffer_pos hz g t))
  have hv := Lift.reduce (ρ:=temp ω e) (F:=withinSet (pads g t)) (p:=p) u1
  have hl := Lift.reduce (ρ:=temp ω e) (F:=withinSet (pads g t)) (p:=p) u2
  rw [Nat.cast_add,Nat.cast_one] at hl
  exact (not_le.mpr (exceeds d w s u))
    (@WordComparison.compare F (Input d) (Column d) (Output d) (Tag N b) d.W d.U
      (DecodedAction.Small d w) (Wide d w) m g t _ _ _ _ _ _ _ _ _
      p e _ ω (ErrorCost.budget d w g t) (m*u.q+buffer g t ζ)
      (((m:ℝ)+1)*u.q+buffer g t ζ) _ (first d w) Δ
      (old d u.i.val) (target d u.i) (identity d u.i) hf he huv hv hl
      (covers d w s u) hh hw hx (positive d w u hz))

end
end SinglePacket
