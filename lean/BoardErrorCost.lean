import BoardArrayBudget
import BoardResidualTransfer
import BoardPacketVolume

/- A charge for one discrepancy. The estimate works uniformly
for every probe family and decoder. The geometric comparison
uses the wider packet for the upper bound. -/
set_option autoImplicit false
set_option maxHeartbeats 910000
namespace ErrorCost
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open ListArrays Placement WordSizes DecodedAction ProbeLists
open ArrayBudget HybridWords
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ Z β Λ v)
variable {p : ℕ} [Fact p.Prime]
    (w : PacketWitness.Witness _ _ _ _ _ p d.S none d.R d.left d.right a k l r
      (DyadicPlan.unitSize r h) β)

def budget (g t : ℝ) :=
  level d g t + dist A (T g)*size (Wide d w) + dist (M t) (T g)*n - n*gain β r +
    t*(vertical M₀ n r N g + log 2)

def fee (g t : ℝ) :=
  ResidualTransfer.fee g t (Input d) (Output d) (DecodedAction.Small d w) (Wide d w) d.U

omit F in
lemma work_eq : work (Fin n) (Fin d.d × w.B) =
    size (Column d) + size (DecodedAction.Small d w) := by
  have : NeZero d.d := ⟨d.dp.ne'⟩
  rw [Column,DecodedAction.Small,power,power,work,Fintype.card_fin,
    ← Nat.card_eq_fintype_card,← size,pair]
  ring

lemma fee_eq {g : ℝ} (hg : 1 ≤ g) (t : ℝ) :
    fee d w g t = dist A (L t)*size (Input d) +
      (dist (M t) (T g)*(size (Output d)+size d.U) +
        (size (DecodedAction.Small d w)+g*size (Wide d w))) := by
  have ha : dist A (L 0) = 1 := AL₀
  have hb : dist (M 0) (T g) = g := MT₀ hg
  rw [fee,ResidualTransfer.fee,ha,hb,one_mul,← pair]
  rfl

lemma bound {g : ℝ} (hg : 1 ≤ g) (t : ℝ) :
    work (Fin n) (Fin d.d × w.B) - n*gain β r +
      t*(vertical M₀ n r N g+log 2) + fee d w g t ≤ budget d w g t := by
  have hu : size d.U ≤ n + size d.W := by
    simpa only [size,Nat.card_eq_fintype_card] using d.aspect
  rw [work_eq,fee_eq d w hg,budget,AT hg]
  unfold level floorCost baseCost
  have hv := PacketVolume.ordered d w
  have hy := mul_le_mul_of_nonneg_left hu (dist_nonneg (x:=M t) (y:=T g))
  unfold size at *
  linarith only [hv,hy]

end
end ErrorCost
