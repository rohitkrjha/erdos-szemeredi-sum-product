import CrossingProof.SignedRows
import CrossingProof.BasicCodes
import CrossingProof.CostProof

/- Chapter 8. §8.5. Local inputs and a uniform polynomial bound for ordinary circuits of fan-in four. The scale exponents do not depend on the circuit description to be simulated. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

open Codec
namespace Scale

variable (s : Scale)
abbrev pidCodec : Codec s.pid := word _
abbrev pinCodec : Codec s.Pin := fin _
abbrev headerCodec : Codec s.Header := s.pidCodec.prod (bool.prod s.pinCodec)
abbrev cablesCodec : Codec s.Cables := pi fun _ => word _
abbrev invocCodec : Codec s.Invoc := s.headerCodec.prod s.cablesCodec

@[simp] lemma pid_len : s.pidCodec.len = s.L := Nat.card_fin _
lemma pin_len : s.pinCodec.len ≤ 2*s.L+1 := by
  rw [pinCodec, len_fin,Nat.clog_le_iff_le_pow (by decide),pow_succ]
  have e : s.D = 2^(2*s.L) := by rw [D,N,←pow_mul,mul_comm]
  have h : 0 < (2:ℕ)^(2*s.L) := by positivity
  rw [e]
  omega
lemma header_len : s.headerCodec.len ≤ 3*s.L+2 := by
  simp only [headerCodec,len_prod,len_bool,pid_len]
  have := s.pin_len
  omega
lemma cables_len : s.cablesCodec.len = s.L*s.n := by
  simp [cablesCodec,len_pi,show (word (Fin s.n)).len = s.n from Nat.card_fin _]

variable [s.Ample] {w : ℕ}

omit [s.Ample] in
lemma fast_pidCodec : s.pidCodec.Fast w s.L := by
  simpa only [Nat.card_fin] using (fast_word (w:=w) (Fin s.L))
lemma fast_pinCodec : s.pinCodec.Fast w (s.B 10020) := by
  refine (fast_fin _).mono ?_
  have a : Nat.clog 2 (s.D+1) ≤ s.B 10006 := by
    have a' := s.pin_len
    rw [pinCodec,len_fin] at a'
    apply a'.trans
    pay_bound s
  pay_bound s
lemma fast_headerCodec : s.headerCodec.Fast w (s.B 10030) :=
  (s.fast_pidCodec.prod (fast_bool.prod s.fast_pinCodec)).mono (by pay_bound s)
omit [s.Ample] in
lemma fast_cablesCodec : s.cablesCodec.Fast w (s.B (peak+10002)) := by
  refine (Fast.pi (fun _ => fast_word _)).mono ?_
  simp only [Nat.card_fin]
  pay_bound s
lemma fast_invocCodec : s.invocCodec.Fast w (s.B (peak+10004)) :=
  (s.fast_headerCodec.prod s.fast_cablesCodec).mono (by pay_bound s)

end Scale

structure Host.Fast {s : Scale} (F : Host s) : Prop where
  bound (p b i c) : |F p b i c| ≤ 1
  digits : Digits 0 s.invocCodec.src (s.B (10^30)) F.run

end SumProductProof

end

