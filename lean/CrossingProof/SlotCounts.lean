import CrossingProof.QueryBudget

/- Chapter 8. §8.5. Pad the slots on each processor to powers of two. Each ordinary seat gets ℓ^1200 slots including its share of the external input data. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.Host

variable (s : Scale)

abbrev Pos (d : ℕ) := Fin (2^d)
abbrev Block (d : ℕ) (A : Type) := Pos d → A
abbrev slotExp : ℕ := peak - 10000 * 10000
abbrev cargoExp : ℕ := slotExp + 12000000
def qh := slotExp*s.T
def ch := cargoExp*s.T
lemma pow_qh : 2^qh s = s.B slotExp := (s.B_eq _).symm
lemma pow_ch : 2^ch s = s.B cargoExp := (s.B_eq _).symm
lemma cargo_factor : 2^ch s = 2^qh s * s.B 12000000 := by
  rw [pow_qh,pow_ch,cargoExp,s.B_add]

abbrev Seat := Option (Pos (qh s))
lemma seat_card : Fintype.card (Seat s) = s.B slotExp + 1 := by simp [Seat,Pos,pow_qh]
lemma seat_natcard : Nat.card (Seat s) = s.B slotExp + 1 := by rw [Nat.card_eq_fintype_card,seat_card]

variable [s.Ample]
lemma seat_bound : Nat.card (Seat s) ≤ s.B (slotExp+1) := by
  rw [seat_natcard]
  polycost s
lemma qh_bound : qh s ≤ s.B 2 := s.local_small (by decide)
lemma ch_bound : ch s ≤ s.B 2 := s.local_small (by decide)
lemma input_bounds : s.N * s.B slotExp ≤ 2 ^ (arity s) ∧ s.D ≤ 2 ^ (arity s) := by
  have b : s.D ≤ 2 ^ (arity s) := by
    rw [Scale.D,Scale.N,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by polycost s)
  exact ⟨(Nat.mul_le_mul_left s.N (Scale.local_bound (s:=s) (a:=slotExp) (by decide))).trans
    (by rw [← pow_two]; exact b),b⟩
lemma requests_bound : Nat.card (Seat s) * (requests s + (arity s + 3)) + 1 ≤ 2^ch s := by
  rw [pow_ch]
  have p := seat_bound s
  polycost s
lemma reads_bound : s.N * (Nat.card (Seat s) * requests s) ≤ 2^(arity s) := by
  have h : Nat.card (Seat s) * requests s ≤ s.B cargoExp := by
    have p := seat_bound s
    polycost s
  refine (Nat.mul_le_mul_left _ (h.trans (Scale.local_bound (by decide)))).trans ?_
  rw [← pow_two]
  exact (input_bounds s).2

end SumProductProof.Host

end

