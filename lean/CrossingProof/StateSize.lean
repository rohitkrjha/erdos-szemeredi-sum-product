import CrossingProof.LocalState
import CrossingProof.RunBudget

/- Chapter 8. §8.5. Store every required trace. The estimated state length is ℓ^(P−8500) at most, even with the extra processor computation. The two endpoint fields leave space for a common branch marker. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable {s : Scale} [s.Ample]

variable (s) (w : ℕ)

lemma queue_depth : (queueNet s).depth ≤ s.B 20100 := by
  have h := qh_bound s
  refine (sorter_depth ..).trans ?_
  polycost s

lemma fast_state : (stateCodec s).Fast w (s.B (slotExp+15000000)) := by
  have t := queue_depth s
  refine ((fast_plan s w).prod (((queueNet s).fast_trace (fast_packet s w)).prod
    (Cargo.fast_cert s w))).mono ?_
  rw [pow_qh]
  polycost s

lemma fast_site : (siteCodec s).Fast w (s.B (slotExp+16000000)) := by
  refine (s.fast_headerCodec.prod (Fast.pi (fun _ => fast_state s w))).mono ?_
  rw [show Nat.card (Dir s) = s.L+1 by simp [Dir]]
  polycost s

lemma length_ok : 2 * (stateCodec s).len < s.n := by
  have h := (fast_state s 0).len_le
  refine lt_of_le_of_lt ?_ (s.B_strictMono (show slotExp+16000000 < peak by decide))
  polycost s

lemma test_mail :
    Test w (siteCodec s).src (s.B (4*peak)) (fun t =>
      Cargo.Check t.1.1 (letters t.1 (t.2 none).1) (fun d => (t.2 d).2.2)) := by
  let f (t : Site s) := letters t.1 (t.2 none).1
  let c := blockCodec (ch s) (letterCodec s)
  let T := (siteCodec s).src ∪ c.ofFn f
  have in0 := Easy.id (siteCodec s) (w:=w) (k:=0)
  have a := easy_letters in0.fst (in0.snd.apply none).fst
  have in1 := (Easy.id (siteCodec s) (w:=w) (k:=1)).more
    (show (siteCodec s).src ⊆ T from Set.subset_union_left)
  have y : c.Easy w T 1 f := (Easy.from_input c f).more Set.subset_union_right
  have test := Cargo.test (z:=fun (t : Site s) d => (t.2 d).2.2) in1.fst.fst y
    (fun d => (in1.snd.apply d).snd.snd)
  have l : (blockCodec (ch s) (letterCodec s)).len ≤ s.B peak := by
    refine (fast_pi_fin (fun _ => fast_letter s w)).len_le.trans ?_
    rw [pow_ch]
    polycost s
  exact (test.after a.make.keep).mono (by polycost s)

lemma test_pass :
    Test w (siteCodec s).src (s.B (5*peak)) (fun t => Check t.1 t.2) := by
  have h := Easy.id (siteCodec s) (w:=w) (k:=0)
  have eq := test_sorted (c:=packetCodec s) (z:=fun (t : Site s) d => (t.2 d).2.1)
    (sorter_quick (h.fst.fst.mono (show 0 ≤ 1 by decide)) (fun _ _ => test_packet_le))
    ((easy_ordinary (h.snd.apply none).fst).mono (Nat.zero_le _))
    (fun d => (h.snd.apply d).snd.fst.mono (Nat.zero_le _))
  refine (eq.and (test_mail s w)).mono ?_
  unfold Net.cost
  rw [pow_qh]
  have e := queue_depth s
  have a := (fast_packet s w).len_le
  polycost s

lemma digits_sign : Digits w (siteCodec s).src (s.B (6*peak)) sign :=
  (Digits.ite (test_pass s w) (digits_weight (((Easy.id (siteCodec s)).snd.apply none).fst))
    (.const (k:=0) 0)).mono (by polycost s)

end SumProductProof.Host

end

