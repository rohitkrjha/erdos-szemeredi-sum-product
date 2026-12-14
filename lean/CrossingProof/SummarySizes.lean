import CrossingProof.SecondBook

/- Chapter 8. §8.7. The per-key count and packet limit are polynomial even when the whole alphabet is much larger. Counting the raw postings before cancellation bounds all grouped fields. -/
set_option autoImplicit false
set_option maxHeartbeats 1770000
noncomputable section
open Classical
namespace SumProductProof.Second

open Soup Codec
variable {s : Scale}

abbrev groupCap (s : Scale) := s.B maxPart
abbrev listDegree : ℕ := maxPart + 300000
abbrev listCap (s : Scale) := s.B listDegree
abbrev width (s : Scale) := s.B 300000
abbrev height (s : Scale) := 2^(shortWidth s)

lemma capacity_slots (s : Scale) : groupCap s * shortWidth s ≤ listCap s := by
  rw [groupCap,shortWidth,← s.B_add]
  exact s.B_mono (by decide)

lemma one_field (s : Scale) : groupCap s ≤ listCap s :=
  s.B_mono (by decide)

variable [s.Ample]
lemma amount_room (s : Scale) [s.Ample] : listCap s * height s ≤ 2^(width s) := by
  rw [listCap,height,s.B_eq,← pow_add]
  have a : listDegree*s.T ≤ s.B 2 := s.local_small (by decide)
  unfold shortWidth
  exact Nat.pow_le_pow_right (by decide) (by polycost s)

lemma small_log (s : Scale) [s.Ample] :
    Nat.clog 2 (listCap s+1) ≤ s.B 2 := by
  have e : listCap s + 1 ≤ s.B (listDegree+2) := by
    unfold listCap
    polycost s
  exact Scale.local_log e (by decide)

lemma max_len (s : Scale) [s.Ample] : width s + 2 ≤ s.B 310000 := by
  unfold width
  polycost s

end SumProductProof.Second

end

