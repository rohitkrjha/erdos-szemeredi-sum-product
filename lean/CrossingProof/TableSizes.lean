import CrossingProof.FinalCodes
import CrossingProof.Volume

/- Chapter 8. §8.7. Counting the indices in the short lookup tables. The stamp inside a cell costs only the logarithm of the number of allowed lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns

variable [s.Ample]

lemma length_count (s : Scale) [s.Ample] : Nat.card (Len s) ≤ s.B (listDegree+2) := by
  rw [Len,Nat.card_fin]
  unfold listCap
  polycost s

lemma sigma_width {Y : Len s → Type} [∀ i, Finite (Y i)]
    (h : ∀ i, Nat.card (Y i) ≤ 2^(s.B 600)) : (tiny (Sigma Y)).len ≤ s.B 620 := by
  rw [len_tiny,Nat.clog_le_iff_le_pow (by decide)]
  have a : Nat.card (Len s) ≤ 2^(s.B 2) := by
    rw [← Nat.clog_le_iff_le_pow (by decide)]
    exact Scale.local_log (length_count s) (by decide)
  refine (Grammar.card_semidirect a h).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by polycost s)

lemma cell_bits : (tiny S.Cell).len ≤ s.B 620 :=
  sigma_width (Y:=fun i => (S.u.kit i).R) fun i => (S.u.tiny i).records

lemma dye_bits : (tiny S.Dye).len ≤ s.B 620 := by
  let inst (m) := (S.u.tiny m).finiteKey
  exact sigma_width (Y:=fun i => (S.u.kit i).K) fun i => (S.u.tiny i).alphabet

lemma pin_bits (B : Book s) : (tiny B.Pin).len ≤ s.B 2 := by
  rw [len_tiny]
  have h (m : Len s) : Nat.card (Fin (B.terminals m)) ≤ s.B (10^16) := by
    rw [Nat.card_fin]; exact B.terminal_limit m
  have e := Grammar.card_semidirect (Y:=fun i => Fin (B.terminals i)) (length_count s) h
  rw [← s.B_add] at e
  exact Scale.local_log e (by decide)

end SumProductProof.Second.Stage

end

