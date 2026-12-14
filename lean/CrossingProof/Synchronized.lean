import CrossingProof.HostPanel

/- Chapter 8. §8.6. A joint input consists of one pin and one assignment to all paired wires. The tuple of terminal words completely identifies this input. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Scale

variable (s : Scale)

abbrev Setting := s.Pin × s.Wiring
def zeroID : s.pid := fun _ => false
def atNode (x : s.Input) (a : s.Setting) (p : s.pid) : s.Invoc := ((p,x p,a.1),a.2.val p)
def words (x : s.Input) (a : s.Setting) (p : s.pid) := s.around (s.atNode x a p)

lemma inject_words (x : s.Input) : Function.Injective (s.words x) := by
  intro a b eq
  have each (p : s.pid) : s.atNode x a p = s.atNode x b p := s.around_inj (congrFun eq p)
  exact Prod.ext (congrArg (fun u => u.1.2.2) (each s.zeroID))
    (Subtype.ext (funext fun p => congrArg Prod.snd (each p)))

def power (a : s.Setting) : ℤ := -(a.1.val : ℤ)
lemma power_nonpos (a : s.Setting) : s.power a ≤ 0 := by simp [power]

open First
lemma all_ports [s.Ample] : ∑ _ : s.pid, s.ports ≤ s.N * s.B z₁ := by
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,pid_card]
  exact Nat.mul_le_mul_left _ (port_bound s)

lemma settings [s.Ample] (x : s.Input) : Fintype.card s.Setting ≤ 2^(s.N*s.B z₁) := by
  apply (Fintype.card_le_of_injective _ (s.inject_words x)).trans
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,pid_card,← pow_mul,
    mul_comm]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (port_bound s))

lemma evaluate_settings {A : Slab s.ports} {F : Host s} (matchF : Handles A F) (x : s.Input) :
    F.val x = ∑ a : s.Setting, (2:ℝ)^(s.power a) *
      ((∏ p, A.value (s.words x a p) : ℤ) : ℝ) := by
  rw [Fintype.sum_prod_type]
  unfold Handles at matchF
  simp only [Host.val,Host.pinCounts,finsum_eq_sum_of_fintype,Int.cast_sum,Finset.mul_sum,
    words,matchF]
  rfl

end SumProductProof.Scale

end

