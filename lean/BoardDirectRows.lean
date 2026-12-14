import InputFacts
import BoardScalePressure
import BoardRationalClash

/- Fix the parameters from the residue rows. Ask for a single
collection with those parameters and compare its decoded packet
to the same ordered integral word. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
namespace DirectRows
noncomputable section
open Classical Ledger
open Real (log exp)

open SpacedRows MatrixSavings IntegerTests PatternModuli FreeRows
open PacketParameters PacketAssembly LocalStack

variable {I : Type} [Fintype I] {m M d A b n s T : ℕ} {θ : ℝ}
    {hk : 2*(8*(b+4+1)+16+(M+m+1)) ≤ Fintype.card I}

theorem compare (src : Source) (ha : 0 < A) (hd : 0 < d) (hn : Large d A n θ)
    (hb : 2 ≤ b) (hbr : b ≤ rdim I m) (hr : rdim I m+1 ≤ 130*b*(d+2))
    (ht : s+1 ≤ T) (hc : ∀ K N : ℕ, 0 < K → ∀ W Λ : ℝ, 0 < W → 1 ≤ Λ →
      Collection hk A n d K N s T θ W Λ) : False := by
  let ι := Fin s
  let B := Pattern I M
  let C := IntegerTests.budget (rdim I m) s
  let ζ := fraction A n
  have hz : 0 < ζ := (fraction_pos n ha).1
  let β : ℝ := 1/((limit ι C:ℝ)+1)
  have hp : 0 < β := by unfold β; positivity
  have hβ : β * limit ι C ≤ 1 := by
    rw [show β = 1/((limit ι C:ℝ)+1) from rfl,one_div,← div_eq_inv_mul]
    exact (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨r,hrr,h,K,g,t,F,S⟩ := BaseScale.choose src (MatrixRoutes.sizeFactor ι)
    (ratio ι C) (HubRoutes.lowFee ι (loss ι C)) (HubRoutes.roundFee ι (loss ι C))
    (PacketScales.need ι B C) ζ hp
  obtain ⟨k,hk'⟩ := exists_nat_gt ((PacketHeights.budget ι C r h:ℝ)/ζ)
  have hk0 : 0 < k := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hk')
  have hk1 : (PacketHeights.budget ι C r h:ℝ) ≤ ζ*k := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hz).mp hk').le
  let α := SpacedRows.many I M m A n k
  let J₀ := T*Fintype.card α
  have ht' : 0 < T := by omega
  have hj : 0 < J₀ := Nat.mul_pos ht' Fintype.card_pos
  have hf : Fintype.card α ≤ J₀ := Nat.le_mul_of_pos_left _ ht'
  let D := cap I M m A n k s J₀
  have hD : 0 < D := ProbeSamples.ceiling_pos ..
  let j := 2^Fintype.card α*D
  have hA : D ≤ j := Nat.le_mul_of_pos_left _ (by positivity)
  have hj' := hD.trans_le hA
  obtain ⟨q,N,L⟩ := WordLength.choose (ScaleBounds.big S hj')
  have V := ScalePressure.valid S L hz hj'
  let W := max 1 (PacketHeights.floor α k r h)
  let Λ := BoundedLetter.gap (q+1) ζ
  let v := WordSizes.threshold B N j (q+1) ζ
  have hW : 0 < W := lt_max_of_lt_left zero_lt_one
  have hΛ : 1 ≤ Λ := BoundedLetter.gap_ge _ hz
  have rows := tests ha hd hn hb hbr hr hk0 hW hj (dvd_mul_right T (Fintype.card α)) hf
    (hc k N hk0 W Λ hW hΛ)
  have use : allowed α B (WittChart.Dim ι) C D J₀ k N r h ζ Λ := by
    rw [show WittChart.Dim ι = s from Fintype.card_fin _]
    exact rows
  obtain ⟨o⟩ := supply (PacketCore.setup hrr) hj' L.height hD hA hk0 hj hk1 hβ
    (PacketHeights.board_exists α D) use v
  let e := PacketCore.arrays L.height o
  obtain ⟨u⟩ := obtain_data e V hj' hz hp.le le_rfl le_rfl
  exact RationalClash.conflict e V hz hp.le u

end
end DirectRows
