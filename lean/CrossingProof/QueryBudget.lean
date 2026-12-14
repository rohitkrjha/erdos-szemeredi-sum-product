import CrossingProof.ScaleLogs
import CrossingProof.BoundedRows
import CrossingProof.RequestCode

/- Chapter 8. §8.5. A gate test has room for ℓ^1050 gates. All of its controls and proposed results fit within ℓ^1100 bits. Each request is at most ℓ bits and can be used directly as a processor address. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec CircuitBook
variable (s : Scale)
abbrev testBudget := s.B 10500000
abbrev arityGate := Soup.fan s
abbrev requests := testBudget s + 1
abbrev arity := Soup.fields s

variable {s} [s.Ample] {I : Type} [Finite I]

lemma link_bound (h : Nat.card I ≤ s.B 3000000) :
    Nat.card (Link I (testBudget s)) ≤ s.B 10600000 := by
  rw [link_card]
  polycost s

lemma link_width (h : Nat.card I ≤ s.B 3000000) :
    (linkCode I (testBudget s)).len ≤ s.B 2 :=
  (len_tiny _).le.trans (Scale.local_log (link_bound h) (by decide))

lemma control_size (h : Nat.card I ≤ s.B 3000000) (w : ℕ) :
    (scriptCode I (testBudget s) (arityGate s)).Fast w (s.B 11000000) := by
  have d := Scale.local_log (link_bound h) (by decide)
  have bound : (linkCode I (testBudget s)).Fast w (s.B 8) :=
    (fast_tiny _).mono (by polycost s)
  refine ((fast_pi_fin (fun _ => fast_pi_fin (fun _ => bound))).prod (fast_word_fin _)).mono ?_
  polycost s

lemma width_bound (h : Nat.card I ≤ s.B 3000000) :
    (reqCode I (testBudget s) (arityGate s)).len ≤ s.L := by
  have y := link_width h
  have p : testBudget s + 1 ≤ s.B 10500001 := by polycost s
  have z := Scale.local_log p (by decide)
  rw [req_len]
  polycost s

lemma four_gate (s : Scale) [s.Ample] : 4 ≤ arityGate s :=
  Scale.Bpay (s.base_size (by decide)) (by decide : 1 ≤ 2500)

end SumProductProof.Host

end

