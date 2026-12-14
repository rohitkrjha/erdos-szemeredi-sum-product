import CrossingProof.RecordFields
import CrossingProof.ScheduleRoom

/- Chapter 8. §8.4. The metadata fit in B(1) bits. One record identifier and eight endpoint indices plus these fields fit in B(t+30) bits. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Grammar

open Filter Scale
lemma data_room (m c : ℕ) : ∀ᶠ s in large,
    dataSize (s.B m) (1+4*s.T) c (s.B c) ≤ 2^(s.B 1) := by
  have vec := (((Short.const 2).mul (Short.budget c)).add (Short.const 1)).power
    (y:=fun s => 1+4*s.T) Params.dim_bound
  exact (((Short.budget m).add (Short.const 1)).mul
    ((Short.const 2).mul ((Short.const (c+1)).mul (vec.mul (Short.const 3))))).tight

lemma block_room (m c t : ℕ) : ∀ᶠ s in large, ∀ {b : ℕ} {D : Type} [Finite D],
    b ≤ s.B m → Nat.card D ≤ 1+4*s.T →
    Nat.card (Block b D c (s.B c) (s.B (t+22))) ≤ 2^(s.B (t+30)) := by
  filter_upwards [data_room m c,large_B 10] with s h a
  intro b D _ hb hd
  rw [block_card]
  have x : dataSize b (Nat.card D) c (s.B c) ≤ dataSize (s.B m) (1+4*s.T) c (s.B c) := by
    unfold dataSize
    gcongr
  apply (Nat.mul_le_mul_left _ (x.trans h)).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have i := s.B_mono (show 1 ≤ t+22 by omega)
  have j := Nat.mul_le_mul_right (s.B (t+22)) a
  rw [← s.B_add] at j
  exact le_trans (by omega : 9*s.B (t+22)+s.B 1 ≤ 10*s.B (t+22)) (j.trans (s.B_mono (by omega)))

end SumProductProof.Grammar

end

