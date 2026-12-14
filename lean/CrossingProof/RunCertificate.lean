import CrossingProof.RunningAudit
import CrossingProof.SortCircuit
import CrossingProof.RippleCircuit

/- Chapter 8. §8.5. A message couples one sorted posting with its proposed running sum. The shifted messages let the processor check its own slots, including the final run at the wrap. -/
set_option autoImplicit false
set_option maxHeartbeats 1560000
noncomputable section
open Classical
namespace SumProductProof.Host.Cargo

open Codec
variable {s : Scale}

abbrev sortNet (s : Scale) := sorter (width s) (Letter s)
abbrev shiftNet (s : Scale) := shift (width s) (Bundle s)
abbrev AccBlock (s : Scale) := Block (ch s) (Acc s)
abbrev Cert (s : Scale) := (sortNet s).Trace × AccBlock s × (shiftNet s).Trace
abbrev certCodec (s : Scale) : Codec (Cert s) :=
  ((sortNet s).traceCodec (letterCodec s)).prod
    ((blockCodec (ch s) (accCodec s)).prod ((shiftNet s).traceCodec (bundleCodec s)))

def bundle (t : (sortNet s).Trace) (u : AccBlock s) : Block (ch s) (Bundle s) :=
  fun j => ((sortNet s).last t j,u j)

def Check (p : s.pid) (x : Mail s) (z : Dir s → Cert s) :=
  let y := bundle (z none).1 (z none).2.1
  (sortNet s).Check p x (fun d => (z d).1) ∧
    (shiftNet s).Check p y (fun d => (z d).2.2) ∧
    ∀ j, Step (slot s _ (p,j)) (y j) ((shiftNet s).last (z none).2.2 j)

variable (x : s.pid → Mail s)
def sorted := (sortNet s).output (flatten s (ch s) x)
def totals := (flatten s (ch s)).symm (running (sorted x))
def message (u : s.pid → AccBlock s) (p : s.pid) :=
  bundle ((sortNet s).trace x p) (u p)
def cert (p : s.pid) : Cert s :=
  ((sortNet s).trace x p, totals x p,(shiftNet s).trace (message x (totals x)) p)

lemma fits_sorted : (∀ d, ∑ j, charge (sorted x j) d ≤ limit d) ↔ Fits x := by
  have e (d) : ∑ j, charge (sorted x j) d = ∑ p, ∑ j, charge (x p j) d :=
    (sorter_sum _ (charge · d)).trans (sum_flatten x (charge · d))
  simp only [e,Fits]

lemma flatten_message (u : s.pid → AccBlock s) (i) :
    flatten s _ (message x u) i = (sorted x i,flatten s _ u i) := by
  obtain ⟨⟨p,j⟩,rfl⟩ := (slot s (ch s)).surjective i
  rw [flatten_slot,flatten_slot]
  rfl

lemma pass_iff (u : s.pid → AccBlock s) :
    (∀ p j, Step (slot s (ch s) (p,j)) (message x u p j)
      ((shiftNet s).last ((shiftNet s).trace (message x u) p) j)) ↔ u = totals x ∧ Fits x := by
  rw [totals,← (flatten s (ch s)).injective.eq_iff,Equiv.apply_symm_apply,← fits_sorted,
    ← steps_iff (sorted x) (sorter_monotone _)]
  conv => rhs; rw [← (slot s (ch s)).forall_congr_right,Prod.forall]
  refine forall_congr' fun p => forall_congr' fun i => ?_
  rw [Net.last_trace,shiftNet,shift_output,flatten_message,flatten_slot]
  rfl

lemma check_iff (v : s.pid → Cert s) :
    (∀ p, Check p (x p) (star v p)) ↔ v = cert x ∧ Fits x := by
  constructor
  · intro h
    have e := ((sortNet s).check_iff x (fun p => (v p).1)).mp (fun p => (h p).1)
    let u p := (v p).2.1
    have r (p) : bundle (star v p none).1 (star v p none).2.1 = message x u p :=
      congrArg (fun z => bundle z (u p)) (congrFun e p)
    have d := ((shiftNet s).check_iff (message x u) (fun p => (v p).2.2)).mp
      (fun p => r p ▸ (h p).2.1)
    obtain ⟨g,fit⟩ := (pass_iff x u).mp (fun p j => by rw [← d,← r]; exact (h p).2.2 j)
    rw [g] at d
    exact ⟨funext fun p => Prod.ext (congrFun e p)
      (Prod.ext (congrFun g p) (congrFun d p)),fit⟩
  · rintro ⟨rfl,h⟩ p
    exact ⟨(sortNet s).trace_check x p,(shiftNet s).trace_check _ p,
      (pass_iff x (totals x)).mpr ⟨rfl,h⟩ p⟩

end SumProductProof.Host.Cargo

end

