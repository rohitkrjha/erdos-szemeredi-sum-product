import CrossingProof.RunCertificate
import CrossingProof.PostingCircuit
import CrossingProof.PostingTest

/- Chapter 8. §8.5. The local state contains its proposed seats, their sorted-order check and the certificate of all posting totals. Prove the fibers of the distributed checks have cardinality zero or one. -/
set_option autoImplicit false
set_option maxHeartbeats 1560000
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable {s : Scale}

abbrev queueNet (s : Scale) := sorter (s.L+qh s) (Packet s)
abbrev State (s : Scale) := Plan s × (queueNet s).Trace × Cargo.Cert s
abbrev stateCodec (s : Scale) : Codec (State s) :=
  (planCodec s).prod (((queueNet s).traceCodec (packetCodec s)).prod (Cargo.certCodec s))
abbrev Star (s : Scale) := Dir s → State s
abbrev Site (s : Scale) := s.Header × Star s
abbrev siteCodec (s : Scale) : Codec (Site s) :=
  s.headerCodec.prod (pi fun _ => stateCodec s)
abbrev States (s : Scale) := s.pid → State s

instance stateFinite : Finite (State s) := (stateCodec s).finite_dom

variable [s.Ample]

def Check (h : s.Header) (z : Star s) :=
  CheckSorted h.1 (ordinary (z none).1) (fun d => (z d).2.1) ∧
  Cargo.Check h.1 (letters h (z none).1) (fun d => (z d).2.2)

def sign (a : Site s) : ℤ := if Check a.1 a.2 then weight (a.2 none).1 else 0
lemma sign_abs (a : Site s) : |sign a| ≤ 1 := by
  unfold sign
  split
  · exact weight_abs _
  decide

variable (x : s.Input) (i : s.Pin)

def stateTerm (z : States s) := ∏ p, sign (header x i p,star z p)
def Passed (z : States s) := ∀ p, Check (header x i p) (star z p)
def certify (v : Plans s) : States s :=
  fun p => (v p,(queueNet s).trace (ordinary ∘ v) p,Cargo.cert (cargo x i v) p)

lemma passed_iff (z : States s) : Passed x i z ↔
    Admissible x i (Prod.fst ∘ z) ∧ z = certify x i (Prod.fst ∘ z) := by
  let v := Prod.fst ∘ z
  rw [admissible_iff,Passed]
  simp only [Check,forall_and]
  change (∀ p, CheckSorted p ((ordinary ∘ v) p) (star (fun t => (z t).2.1) p)) ∧
    (∀ p, Cargo.Check p (cargo x i v p) (star (fun t => (z t).2.2) p)) ↔ _
  rw [sorted_iff,Cargo.check_iff]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨⟨b,d⟩,funext fun p => Prod.ext rfl (Prod.ext (congrFun a p) (congrFun c p))⟩
  · rintro ⟨⟨b,d⟩,e⟩
    exact ⟨⟨congrArg (fun z p => (z p).2.1) e,b⟩,congrArg (fun z p => (z p).2.2) e,d⟩

lemma state_count : ∑ᶠ z, stateTerm x i z = score x i := by
  unfold score
  refine sum_on_support (fun v => certify x i v.val) ?_ ?_ ?_
  · intro v u e
    exact Subtype.ext (congrArg (fun y => Prod.fst ∘ y) e)
  · intro v
    have good := (passed_iff x i (certify x i v.val)).mpr ⟨v.property,rfl⟩
    exact Finset.prod_congr rfl fun p _ => ite_eq_left (good p)
  · intro z hz
    have ok : Passed x i z := by
      intro p
      by_contra h
      exact hz (Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right h))
    obtain ⟨a,e⟩ := (passed_iff x i z).mp ok
    exact ⟨⟨_,a⟩,e.symm⟩

end SumProductProof.Host

end

