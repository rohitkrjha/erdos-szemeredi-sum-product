import BoardSymbolVolume
import BoardBoundedLetter
import BoardIdealPrice

/- A simultaneous certificate for the selected layer. All arrays
here are fixed before the residue prime is chosen. -/
set_option autoImplicit false
set_option maxHeartbeats 1180000
namespace LocalStack
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open ProbeLists SelectedPosition StationaryStack BoundedLetter ArrayBudget Placement
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ ζ β Λ v)

def arena (g t : ℝ) (m : ℕ) : Board Plane (PacketVolume.Trial d m) :=
  record g t _ _ _ _ _ _ _
def goal (i : Fin N) (m : ℕ) : PacketVolume.Trial d m → ℤ :=
  ideal (old d i.val) (identity d i) m

structure Data (g t : ℝ) (m : ℕ) where
  i : Fin N
  q : ℝ
  qpos : 0 ≤ q
  upper : q ≤ level d g t + dist (M t) (T g)*n
  lower : level d g t - debit M₀ n r t ≤ q
  plain : charges.qval (disp d g t) (Int.cast ∘ old d i.val) ≤ ↑q
  word : ∀ j, 0 < j → j ≤ m+1 →
    charges.qval (mark d g t j) (Int.cast ∘ focal d i j) ≤ ↑(j*q + buffer g t ζ)
  live : goal d i m ≠ 0
  ideal : (m:ℝ)*q+(level d g t - debit M₀ n r t)+IdealPrice.price g t (log (↑m+1)) ≤
    charges.qreal (arena d g t m) (Int.cast ∘ goal d i m)

variable
    (D : PacketCore.ArrayData b M₀ a k l r h n N ζ ζ β Λ v)
variable {g t : ℝ} {m : ℕ} (s : ArrayBudget.Valid M₀ a k l r h n N m ζ β g t)
include s in
theorem obtain_data (hn : 0 < n)
    (hz : 0 < ζ) (hb : 0 ≤ β) (hs : gap (m+1) ζ ≤ Λ)
    (hv : WordSizes.threshold b N n (m+1) ζ ≤ v) :
    Nonempty (Data D g t m) := by
  have hN := SymbolVolume.layers D s
  rw [show (m:ℝ)+1 = ↑(m+1:ℕ) by simp] at hN
  obtain ⟨i,hi,hlo,hup,hp⟩ := at_step D s.far hz hb (Nat.succ_pos m) s.height hN
  let q := cost D g t i.val
  have hu := SymbolVolume.overhead D s
  have he : charges.qval (disp D g t) (Int.cast ∘ old D i.val) = ↑q :=
    charges.qval_eq _ (real_of_lower _ (StockBounds.low_old D t s.far hz hb s.height hi)).1
  have hid := (WithBot.coe_le_coe.mpr
    (sub_le_sub_left hu (level D g t))).trans (StockBounds.low_identity D t s.far i)
  have hy := IdealPrice.lower s.tilt s.nonneg s.small _ _ he.ge hid m
  rw [← WordComparison.cast] at hy
  have hw := real_of_lower _ hy
  refine ⟨i,q,charges.real_nonneg ..,hup,(sub_le_sub_left hu _).trans hlo,
    he.le,?_,by intro e; unfold goal at e; exact hw.1 (by ext; simp [e]),hw.2⟩
  intro j hj hm
  refine (BoundedLetter.bound D i hn hz hj hm hs hv hp).trans (WithBot.coe_le_coe.mpr ?_)
  have hr : (j:ℝ) * (1 / (↑(m+1:ℕ):ℝ)) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hm
  unfold buffer q
  linarith only [hr]

end
end LocalStack
