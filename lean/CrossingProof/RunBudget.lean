import CrossingProof.RunCertificate
import CrossingProof.RunCircuit

/- Chapter 8. §8.5. Bound all sorting, shift and accumulator certificates by one polynomial. A fixed number of additional bits in a local Boolean circuit never depends on the simulated specification. -/
set_option autoImplicit false
set_option maxHeartbeats 2930000
noncomputable section
open Classical
namespace SumProductProof.Host.Cargo

open Codec
variable {s : Scale}

variable (s) [s.Ample] (w : ℕ)
lemma fast_acc : (accCodec s).Fast w (s.B 1000200) := by
  have a := bits_bound s
  exact (fast_signed _).mono (by polycost s)
lemma fast_bundle : (bundleCodec s).Fast w (s.B 1000300) :=
  ((fast_letter s w).prod (fast_acc s w)).mono (by polycost s)
lemma sort_depth : (sortNet s).depth ≤ s.B 20100 := by
  have h := ch_bound s
  refine (sorter_depth ..).trans ?_
  unfold width
  polycost s
lemma shift_len : (shiftNet s).depth ≤ s.B 10100 := by
  have h := ch_bound s
  rw [shiftNet,shift_depth,width]
  polycost s

lemma fast_cert : (certCodec s).Fast w (s.B (cargoExp + 1500000)) := by
  have a := sort_depth s
  have b := shift_len s
  have u := (sortNet s).fast_trace (fast_letter s w)
  have v := (shiftNet s).fast_trace (fast_bundle s w)
  have t := fast_pi_fin (n:=2^ch s) (fun _ => fast_acc s w)
  refine (u.prod (t.prod v)).mono ?_
  rw [pow_ch]
  polycost s

variable {s w} {σ : Type} {D : Signals σ} {p : σ → s.pid}

lemma test {x : σ → Mail s} {z : σ → Dir s → Cert s} (a : s.pidCodec.Easy w D 1 p)
    (y : (blockCodec _ (letterCodec s)).Easy w D 1 x)
    (u : ∀ d, (certCodec s).Easy w D 1 (fun t => z t d)) :
    Test w D (s.B (2*peak)) (fun t => Check (p t) (x t) (z t)) := by
  have e : (blockCodec _ (bundleCodec s)).Easy w D 1 (fun t =>
      bundle (z t none).1 (z t none).2.1) :=
    easy_pi_iff.mpr fun i =>
      (((u none).fst.apply (Fin.last _)).apply i).prod ((u none).snd.fst.apply i)
  have f (j) := test_step a (e.apply j) (((u none).snd.snd.apply (Fin.last _)).apply j) j
  have g := (sortNet s).test (z:=fun t d => (z t d).1)
    (sorter_quick a (fun _ _ => test_letter_le)) y (fun d => (u d).fst)
  have h := (shiftNet s).test (z:=fun t d => (z t d).2.2)
    (shift_quick a (bundleCodec s)) e (fun d => (u d).snd.snd)
  have c := ch_bound s
  have t := sort_depth s
  have d := shift_len s
  have i := (fast_letter s w).len_le
  have j := (fast_bundle s w).len_le
  refine (g.and (h.and (test_all_fin f))).mono ?_
  unfold Net.cost
  rw [pow_ch]
  polycost s

end SumProductProof.Host.Cargo

end

