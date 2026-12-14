import CrossingProof.GroupPanels

/- Chapter 8. §8.7. Profiles are finite sets, with one header and its packet list for each selected key. The external inequalities inspect only these fields. Selection of no keys is allowed. -/
set_option autoImplicit false
set_option maxHeartbeats 1790000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)


abbrev allowance (s : Scale) := s.N * s.B (peak-gap)

@[ext] structure Profile where
  data : Finset (B.A.Key × B.Job)
  unique : Set.InjOn Prod.fst (↑data : Set (B.A.Key × B.Job))

instance profile_fin : Finite B.Profile :=
  Finite.of_injective Profile.data (fun _ _ h => Profile.ext h)

namespace Profile
variable {B} (p : B.Profile)
abbrev Used := ↥p.data
abbrev key (i : p.Used) := i.val.1
abbrev item (i : p.Used) := i.val.2
abbrev len (i : p.Used) := (p.item i).1
abbrev head (i : p.Used) := (p.item i).2.1
abbrev packets (i : p.Used) := (p.item i).2.2
abbrev bits (i : p.Used) := B.wordAt (B.field (p.key i) (p.item i))

lemma distinct : Function.Injective p.key :=
  fun i j h => Subtype.ext (p.unique i.property j.property h)

def volume := ∑ i : p.Used, (1+(p.len i).val)
def mass := ∑ i : p.Used, (p.head i).1.val
def shift := ∑ i : p.Used, (p.head i).2.val
def totals := ∑ i : p.Used, read (p.packets i)

structure Allowed (x : s.Input) : Prop where
  size : p.volume ≤ allowance s
  card : p.mass ≤ B.A.cap
  lo : -(s.D : ℤ) ≤ p.shift
  hi : p.shift ≤ 0
  charge : ∀ c, p.totals c + ∑ z, B.A.extCharge z (x z) c ≤ (B.A.threshold c).toNat

abbrev Choices := ∀ i : p.Used, B.Choice (p.key i) (p.item i)
def gather (v : p.Choices) := ∑ i, (v i).val
def priced (P : B.Panels) : ℝ :=
  (2:ℝ)^p.shift * ((∏ i, (P (p.len i)).value (p.bits i) : ℤ) : ℝ)

end Profile

abbrev Selected (x : s.Input) := {p : B.Profile // p.Allowed x}
def total (P : B.Panels) (x : s.Input) :=
  ∑ᶠ p : B.Selected x, p.val.priced P

end SumProductProof.Second.Book

end

