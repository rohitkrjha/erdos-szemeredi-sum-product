import PacketScales
import RealSumProduct

/- Data of the comparison and the specialization supplied by the
integer matrices. This part works entirely over Mathlib. -/
set_option autoImplicit false
set_option maxHeartbeats 790000
namespace PacketCore
noncomputable section
open Classical Finset PacketParameters PacketAssembly
open PacketWitness DyadicPlan RealSumProduct
open Real (log exp)
variable {ι b α : Type} [Fintype ι] [DecidableEq ι] [Fintype b] [Fintype α]
  {C r h n N k l a M : ℕ} {v ζ Z β Λ : ℝ}

structure ArrayData (b : Type) [Fintype b] (M a k l r h n N : ℕ)
    (ζ Z β Λ v : ℝ) where
  U : Type
  W : Type
  X : Type
  Y : Type
  [finU : Fintype U]
  [finW : Fintype W]
  [finX : Fintype X]
  [finY : Fintype Y]
  [inhU : Nonempty U]
  [inhW : Nonempty W]
  [inhX : Nonempty X]
  [inhY : Nonempty Y]
  H : Fin N → ℝ
  positive : ∀ i, 0 < H i
  sep : ∀ i j, i < j → Λ * H i ≤ H j
  S : Fin N → Option b → Matrix U W ℤ
  aspect : log (Fintype.card U) ≤ n + log (Fintype.card W)
  separate : ∀ i l k, l ≠ k → ∀ a q u, S i l a q * S i k a u = 0
  big : ∀ i l a q, |(S i l a q:ℝ)| ≤ exp (H i)
  small : ∀ i a q, |(S i none a q:ℝ)| ≤ exp (ζ*H i)
  factors : ∀ i, ∃ (e : ℕ) (g : b → ℕ), (∀ j, 0 < g j) ∧
    (∀ j a q, (g j:ℤ)^e ∣ S i (some j) a q) ∧ 2*ζ*H i ≤ e * log (univ.lcm g : ℕ)
  d : ℕ
  dp : 0 < d
  left : Fin d → X
  right : Fin d → Y
  uniformL : UniformLists.Uniform left
  uniformR : UniformLists.Uniform right
  symbolsL : log (Fintype.card X) ≤ M*r
  symbolsR : log (Fintype.card Y) ≤ M*unitSize r h
  R : Fin N → Fin n → Matrix (Fin d) (Fin d) ℤ
  regular : ∀ i j, (R i j).det ≠ 0
  bound : ∀ i j y x, |(R i j y x:ℝ)| ≤ exp (Z * H i/(4*n))
  tall : ∀ i, v * (1 + log (Fintype.card U) + log (Fintype.card W) + log d) ≤ H i
  packets : ∃ e : ℕ, ∀ z : ℕ, ∃ p > z, ∃ _ : Fact p.Prime,
    ∃ w : Witness _ _ _ _ _ p S none R left right a k l r (unitSize r h) β,
      Fintype.card w.V ≤ p^e

attribute [instance] ArrayData.finU ArrayData.finW ArrayData.finX ArrayData.finY
  ArrayData.inhU ArrayData.inhW ArrayData.inhX ArrayData.inhY

lemma rows {u w c n : ℕ} (hw : 0 < w) (hu : w ≤ u)
    (hb : u ≤ c*w) (hc : 0 < c) (hn : c ≤ n) : log u ≤ n + log w := by
  have hp := hw.trans_le hu
  have hm := Real.log_le_log (by positivity : (0:ℝ)<u) (Nat.cast_le.mpr hb)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at hm
  linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<c),
    show (c:ℝ) ≤ n by exact_mod_cast hn]

def arrays (hn : 0 < N) (d : Output ι b α C r h n N ζ Z β Λ v) :
    ArrayData b (MatrixRoutes.sizeFactor ι) (ratio ι C) (HubRoutes.lowFee ι (loss ι C))
      (HubRoutes.roundFee ι (loss ι C)) r h n N ζ Z β Λ v where
  U := d.U
  W := d.W
  X := HubRoutes.Alphabet ι r
  Y := HubRoutes.Alphabet ι (unitSize r h)
  inhU := Fintype.card_pos_iff.mp (d.test.dim.trans_le (ProbeRank.size d.test ⟨0,hn⟩))
  inhW := Fintype.card_pos_iff.mp d.test.dim
  inhX := ⟨d.left ⟨0,d.dp⟩⟩
  inhY := ⟨d.right ⟨0,d.dp⟩⟩
  H i := d.J*d.H i
  positive i := mul_pos (Nat.cast_pos.mpr d.jpos) (zero_lt_one.trans_le (d.hp i))
  sep i j hij := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (d.sep i j hij) (Nat.cast_nonneg _)
  S := d.S
  aspect := rows d.test.dim (ProbeRank.size d.test ⟨0,hn⟩) d.test.ratio d.apos d.aspect
  separate := d.test.separate
  big := d.test.big
  small := d.test.small
  factors := d.test.factors
  d := d.d
  dp := d.dp
  left := d.left
  right := d.right
  uniformL := d.uniformL
  uniformR := d.uniformR
  symbolsL := PacketScales.box ι _
  symbolsR := PacketScales.box ι _
  R := d.R
  regular := d.regular
  bound := d.small
  tall := d.tall
  packets := ⟨_,d.packets⟩

lemma setup (hr : PacketScales.need ι b C ≤ r) : Setup ι C r := by
  unfold PacketScales.need at hr
  have hx := Nat.lt_two_pow_self (n:=r)
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

end
end PacketCore
