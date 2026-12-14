import CrossingProof.SlotOrder
import CrossingProof.QueueOrder
import CrossingProof.BoxAddresses

/- Chapter 8. §8.5. The global checks on plans enforce the constraints in the signed sum. At each pin count the admissible plans with the product of their weights. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable (s : Scale)

abbrev Plan := Seat s → Packet s
abbrev Plans := s.pid → Plan s
abbrev planCodec : Codec (Plan s) := pi fun _ => packetCodec s

lemma fast_plan [s.Ample] (w : ℕ) :
    (planCodec s).Fast w (s.B (slotExp + 11200000)) := by
  refine (Fast.pi (fun _ => fast_packet s w)).mono ?_
  have e := seat_bound s
  polycost s

variable {s}

def header (x : s.Input) (i : s.Pin) (p : s.pid) : s.Header := (p,x p,i)
def tag (h : s.Header) : Seat s → Option s.Header := fun a => a.elim (some h) (fun _ => none)
def ordinary (u : Plan s) : Block (qh s) (Packet s) := fun i => u (some i)
def queue (v : Plans s) := flatten s (qh s) (ordinary ∘ v)

def weight (u : Plan s) : ℤ := ∏ a, (u a).body.wt.val
def weights (v : Plans s) : ℤ := ∏ p, weight (v p)

lemma weight_abs (u : Plan s) : |weight u| ≤ 1 := by
  unfold weight
  generalize (Finset.univ : Finset (Seat s)) = t
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t e ih =>
    rw [Finset.prod_insert e,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (wt_abs _)).trans ih

variable [s.Ample]

def Permitted (x : s.Input) (i : s.Pin) (v : Plans s) :=
  ∀ p a, Allowed x (tag (header x i p) a) (v p a)

structure Admissible (x : s.Input) (i : s.Pin) (v : Plans s) : Prop where
  permitted : Permitted x i v
  sorted : Monotone (queue v)
  box (b) : ∑ p, ∑ a, notesAmt (v p a).body.notes b ≤ b.1.toNat
  special (j) : ∑ p, ∑ a, ((v p a).body.special j).val ≤ 0

def score (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ v : {v // Admissible x i v}, weights v.val

end SumProductProof.Host

end

