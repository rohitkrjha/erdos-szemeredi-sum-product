import CrossingProof.RunningSums
import CrossingProof.RippleCircuit
import CrossingProof.SignedTotals

/- Chapter 8. §8.5. The indicator selecting the threshold is a projected bit. Verify the signed accumulator equality with one extra carry bit and compare the final total even when the next address wraps to the first slot. -/
set_option autoImplicit false
set_option maxHeartbeats 1560000
noncomputable section
open Classical
namespace SumProductProof.Host.Cargo

open Codec
variable {s : Scale}

variable {σ : Type} {D : Signals σ} {w k : ℕ}

lemma threshold_bit {x : σ → Addr s} (a : (addrCodec s).Easy w D k x) :
    Bit w D k (fun t => threshold (x t)) := by
  refine (a.getLeft? (.inr (.inl ()))).congr fun t => ?_
  dsimp only
  cases x t <;> rfl

lemma digits_limit {x : σ → Addr s} (a : (addrCodec s).Easy w D k x) :
    Digits w D (k+1) (fun t => limit (x t)) :=
  fun j => (threshold_bit a).map (fun v => (v.toNat : ℤ).testBit j)

variable [s.Ample]
lemma bits_bound (s : Scale) [s.Ample] : bits s ≤ s.B 1000100 := by
  have a := ch_bound s
  unfold bits width
  polycost s

lemma test_step {p : σ → s.pid} {x y : σ → Bundle s} (a : s.pidCodec.Easy w D 1 p)
    (f : (bundleCodec s).Easy w D 1 x) (g : (bundleCodec s).Easy w D 1 y) (i : Pos (ch s)) :
    Test w D (s.B 10000000) (fun t => Step (slot s _ (p t,i)) (x t) (y t)) := by
  obtain ⟨u,v⟩ := easy_letter_iff.mp f.fst
  obtain ⟨r,_⟩ := easy_letter_iff.mp g.fst
  let C t := Cut (slot s _ (p t,i)) (x t).1 (y t).1
  have cs : Test w D (s.B 1100000) C := by
    have b := ch_bound s
    have z := (fast_addr s w).len_le
    exact ((test_slot_zero a i).or (u.eq r).not).mono (by polycost s)
  let y0 t := if C t then (0:ℤ) else (y t).2.val
  have ym := Digits.ite cs (.const (k:=0) 0) g.snd.signed_val
  have ym0 (t) : (y0 t).natAbs ≤ 2^bits s := by
    unfold y0
    split
    · simp
    · exact (y t).2.property
  have plus (t) : ((x t).1.amt.val + y0 t).natAbs ≤ 2^(bits s+1) := by
    rw [pow_succ,mul_two]
    refine (Int.natAbs_add_le ..).trans (Nat.add_le_add ?_ (ym0 t))
    exact (x t).1.amt.property.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
  have n := bits_bound s
  have cmp := f.snd.signed_val.eq (v.signed_val.add ym (bits s+1) plus) (bits s+1)
    (fun t => (x t).2.property.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) plus
  have last := g.snd.signed_val.le (digits_limit r) (bits s)
    (fun t => (y t).2.property) (fun _ => (limit_small _).trans (Nat.pow_pos (by decide)))
  exact (cmp.and (cs.imp last)).mono (by polycost s)

end SumProductProof.Host.Cargo

end

