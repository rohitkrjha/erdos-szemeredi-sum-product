import CrossingProof.SeatLicense
import CrossingProof.QueueOrder

/- Chapter 8. §8.5. The chosen memory forces both the row and the entire gate script, including the script of an unused seat. At the exterior seat it forces the actual input evaluation. -/
set_option autoImplicit false
set_option maxHeartbeats 1470000
noncomputable section
open Classical
namespace SumProductProof.Host.Sim.Session

open Codec
variable {s : Scale} [s.Ample] {A : Soup s} {S : Sim A} (J : S.Session)

def ord (a : Option A.Row) : Packet s := ⟨S.padded a,J.code (none,S.padded a)⟩
def ext (h : s.Header) : Packet s := ⟨S.exterior h,J.code (some h,S.exterior h)⟩

lemma ord_injective : Function.Injective J.ord :=
  fun _ _ e => S.padded_injective (congrArg Packet.body e)

lemma forced_ord (u : Packet s) :
    Allowed J.input none u ↔ ∃ r, J.ord r = u := by
  rw [J.accepted]
  rcases u with ⟨a,u⟩
  change (∃ r, S.padded r = a) ∧ J.code (none,a) = u ↔ _
  constructor
  · rintro ⟨⟨r,rfl⟩,rfl⟩
    exact ⟨r,rfl⟩
  · rintro ⟨r,e⟩
    have g : S.padded r = a := congrArg Packet.body e
    refine ⟨⟨r,g⟩,?_⟩
    rw [← g]
    exact congrArg Packet.script e

lemma forced_ext (h : s.Header) (u : Packet s) :
    Allowed J.input (some h) u ↔ J.ext h = u := by
  rw [J.accepted]
  rcases u with ⟨a,u⟩
  change S.exterior h = a ∧ J.code (some h,a) = u ↔ _
  constructor
  · rintro ⟨rfl,rfl⟩
    rfl
  · intro e
    have g : S.exterior h = a := congrArg Packet.body e
    refine ⟨g,?_⟩
    rw [← g]
    exact congrArg Packet.script e

lemma ordinary_order {r : A.Row} : ¬ J.ord none ≤ J.ord (some r) :=
  Packet.empty_last rfl rfl

end SumProductProof.Host.Sim.Session

end

