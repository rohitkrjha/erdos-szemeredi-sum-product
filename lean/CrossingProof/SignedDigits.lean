import CrossingProof.Alphabet

/- Chapter 8. §8.2. Split signed integers into bounded digits, with the final digit allowed to be negative. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

open Crossing
variable {w s d : ℕ}

lemma digits (n : ℕ) (x : ℤ) (h : |x| ≤ 2^n) :
    ∃ u : Fin (n+1) → ℤ, (∀ i, |u i| ≤ 1) ∧ x = ∑ i, 2^i.val * u i := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => x,fun _ => by simpa using h,by simp⟩
  | succ n ih =>
    rw [pow_succ,abs_le] at h
    obtain ⟨a,ha,r⟩ := ih (x/2) (by rw [abs_le];omega)
    let u : Fin (n+2) → ℤ := Fin.cons (x%2) a
    refine ⟨u,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [u,Fin.cons_zero,abs_le];omega
      exact ha j
    rw [Fin.sum_univ_succ]
    simp only [u,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,pow_zero,one_mul,
      pow_succ',mul_assoc,← Finset.mul_sum,← r]
    omega

def Piece.small (t : Piece s) (b : ℕ) := ∀ v, (t.rule v).Small b
lemma Piece.small.mono {t : Piece s} {b c : ℕ} (h : t.small b) (e : b ≤ c) : t.small c :=
  fun i => (h i).mono e

def Piece.term (t : Piece s) (x : Bdy w s) : ℝ := (2:ℝ)^t.e * (t.eval (encode x):ℝ)

lemma card_bdy : Fintype.card (Bdy w s) = 2^(2*w*s) := by
  simp [Bdy,Msg,Label,two_mul,pow_add,pow_mul]

end SumProductProof.Patch

end

