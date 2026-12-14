import CrossingProof.LinearBudget
import CrossingProof.SharpGrowth

/- Chapter 8. §8.6. Use ten times the processor address length as the name length. The number of rounds and the width of a single counter are bounded separately. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
open Classical
namespace SumProductProof.Separator.Fast

variable (s : Scale) [s.Ample]

abbrev names (s : Scale) := 2^(10*s.L)
abbrev radius (s : Scale) := s.B shrinkBy
abbrev steps (s : Scale) := rounds (radius s)

lemma idx_rad : Nat.log 2 (radius s) ≤ s.B 2 := by
  rw [radius,s.B_eq,Nat.log_pow (by decide)]
  exact s.local_small (by decide)

lemma steps_le : steps s+1 ≤ s.B 7 := by
  have t := idx_rad s
  unfold steps rounds batches
  polycost s

lemma base_size : base (names s) (radius s) ≤ s.B 10010 := by
  have t := idx_rad s
  unfold base names
  rw [Nat.log_pow (by decide)]
  polycost s

lemma fits {a : ℕ} (h : a ≤ 4*names s+1) : (Codec.fin a).len ≤ s.B 10010 := by
  rw [Codec.len_fin,Nat.clog_le_iff_le_pow (by decide)]
  exact h.trans ((room _ (radius s)).trans (Nat.pow_le_pow_right (by decide) (base_size s)))

lemma array_length {α I : Type} [Finite I] (c : Codec α) :
    (Codec.pi fun _ : I => c).len = Nat.card I * c.len := by
  let := Fintype.ofFinite I
  simp [Codec.len_pi,Nat.card_eq_fintype_card]

lemma input_length :
    (input (names s) (steps s)).len ≤ s.B 10040 := by
  have u := fits s (a:=names s) (by omega)
  have v := fits s (a:=names s+1) (by omega)
  have w := fits s (a:=4*names s+1) le_rfl
  have z := fits s (a:=names s*4+1) (by omega)
  have l : (Codec.fin 4).len ≤ s.B 1 :=
    Codec.len_port.le.trans s.two_B
  have g := steps_le s
  have h := Nat.le_of_succ_le g
  have stat (M : ℕ) : (Codec.pi (fun _ : Round.Stat => sumRow M)).len = 258*(sumRow M).len := by
    rw [array_length,Round.stat_card]
  simp only [input,alphabet,round,Codec.len_prod,array_length,stat]
  simp only [Trial,Nat.card_fin]
  unfold sumRow
  erw [Codec.len_prod,Codec.len_prod,Codec.len_prod]
  polycost s

end SumProductProof.Separator.Fast

end

