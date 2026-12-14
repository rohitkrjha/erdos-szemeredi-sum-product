import BoardStackLower
import BoardProbeLists
import PacketLeft

/- Bounds for three arrays in the rational comparison.
The lower bound for the old stack uses only its first tag. -/
set_option autoImplicit false
set_option maxHeartbeats 1060000
namespace StockBounds
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]
open ListArrays StackLower StackUpper ProbeLists

variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ Z β Λ v)

omit F in
lemma has_inverse (hβ : 0 ≤ β) (i : Fin N) :
    ∃ L : Matrix d.W d.U ℚ, L * (d.S i none).map (Int.cast : ℤ → ℚ) = 1 := by
  obtain ⟨_,hp⟩ := d.packets
  obtain ⟨p,_,h,w,_⟩ := hp 0
  exact PacketLeft.independent w hβ i

omit F in
include d in
lemma has_space (hz : 0 < ζ) (i : Fin N) : Nonempty b := by
  by_contra! he
  obtain ⟨e,g,_,_,hs⟩ := d.factors i
  have hu : Finset.univ.lcm g = 1 := by simp
  rw [hu,Nat.cast_one,Real.log_one,mul_zero] at hs
  have hi := d.positive i
  exact (not_le.mpr (by positivity)) hs

variable {g : ℝ} (t : ℝ)
open Placement

def debit (g t : ℝ) := loss g t (Input d) (Output d)

lemma low_old (hg : 1 ≤ g) (hz : 0 < ζ) (hβ : 0 ≤ β) (hn : 0 < N) {s : ℕ} (hs : 0 < s) :
    ↑(level d g t - debit d g t) ≤ charges.qval (disp d g t) (Int.cast ∘ old d s) := by
  have : NeZero d.d := ⟨d.dp.ne'⟩
  let i : Fin N := ⟨0,hn⟩
  obtain ⟨j⟩ := has_space d hz i
  obtain ⟨R,hR⟩ := regular d i
  obtain ⟨L,hL⟩ := has_inverse d hβ i
  obtain ⟨G,hG⟩ := RationalInverses.separate _ (d.S i (some j)) hL
    (d.separate i none (some j) (by simp))
  unfold old
  rw [cast_pile]
  apply StackLower.bound hg t (uniformL d) (uniformR d) (i,some j) hR (E:=G)
  simpa [prior,i,hs] using hG

lemma top (g : ℝ) (s : ℕ) :
    charges.qval (disp d g t) (Int.cast ∘ old d s) ≤
      ↑(level d g t + dist (M t) (T g) * n) := by
  have : NeZero d.d := ⟨d.dp.ne'⟩
  unfold old
  rw [cast_pile]
  refine (StackUpper.bound _ _ g t _ _).trans (WithBot.coe_le_coe.mpr ?_)
  have ha : log (Nat.card d.U) ≤ n + log (Nat.card d.W) := by
    simpa only [Nat.card_eq_fintype_card] using d.aspect
  unfold level floorCost
  linarith only [mul_le_mul_of_nonneg_left ha (dist_nonneg (x:=M t) (y:=T g))]

lemma low_target (hg : 1 ≤ g) (hβ : 0 ≤ β) (i : Fin N) :
    ↑(level d g t - debit d g t) ≤ charges.qval (disp d g t) (Int.cast ∘ target d i) := by
  have : NeZero d.d := ⟨d.dp.ne'⟩
  obtain ⟨R,hR⟩ := regular d i
  obtain ⟨G,hG⟩ := has_inverse d hβ i
  unfold target
  rw [cast_pile]
  apply StackLower.bound hg t (uniformL d) (uniformR d) (i,none) hR (E:=G)
  simpa [attach] using hG

lemma low_identity (hg : 1 ≤ g) (i : Fin N) :
    ↑(level d g t - debit d g t) ≤ charges.qval (idealDisp d g t) (Int.cast ∘ identity d i) := by
  have : NeZero d.d := ⟨d.dp.ne'⟩
  obtain ⟨R,hR⟩ := regular d i
  unfold identity
  rw [cast_pile]
  apply StackLower.bound hg t (uniformL d) (uniformR d) (i,none) hR (E:=1)
  simp [attach,Matrix.map_one]

end
end StockBounds
