import CrossingProof.PanelScales

/- Chapter 8. §8.5. Addresses, the shared pin and reversed readout of a single cable at its two endpoints. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

def peak : ℕ := 10000 * 10^10
def gap : ℕ := 10000 * 10^6

namespace Scale

variable (s : Scale)
abbrev n := s.B peak
abbrev pid := Fin s.L → Bool
abbrev Input := s.pid → Bool
abbrev Pin := Fin (s.D + 1)
abbrev Cables := Fin s.L → Fin s.n → Bool
abbrev Header := s.pid × Bool × s.Pin
abbrev Invoc := s.Header × s.Cables

def neighbor (p : s.pid) (a : Fin s.L) : s.pid :=
  fun j => if j = a then !(p a) else p j

lemma neighbor_neighbor (p : s.pid) (a : Fin s.L) :
    s.neighbor (s.neighbor p a) a = p := by
  funext j
  by_cases h : j = a <;> simp [neighbor,h]

def Paired (c : s.pid → s.Cables) : Prop :=
  ∀ p a j, c p a j = c (s.neighbor p a) a j.rev

abbrev Wiring := {c : s.pid → s.Cables // s.Paired c}

lemma pid_card : Fintype.card s.pid = s.N := by simp [pid,N]

end Scale

abbrev Host (s : Scale) := s.pid → Bool → s.Pin → s.Cables → ℤ

namespace Host
variable {s : Scale} (F : Host s)

def run (u : s.Invoc) : ℤ := F u.1.1 u.1.2.1 u.1.2.2 u.2

def pinCounts (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ c : s.Wiring, ∏ p, F p (x p) i (c.val p)

def val (x : s.Input) : ℝ := ∑ i : s.Pin, (2 : ℝ)^(-(i.val : ℤ)) * F.pinCounts x i

end Host

end SumProductProof

end

