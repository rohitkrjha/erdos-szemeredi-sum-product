import CrossingProof.HistoryCircuit
import CrossingProof.EnvironmentCode

/- Chapter 8. §8.3. A uniform circuit bound at any admissible budget. The key is a direct projection from the last round. -/
set_option autoImplicit false
set_option maxHeartbeats 1420000
noncomputable section
open Classical
namespace SumProductProof.Separator.Fast

open SumProductProof.Graded
variable {M Q t n : ℕ} {σ : Type} {S : Source σ} {b : Budget}

lemma key_easy {w k : ℕ} :
    (Codec.fin M).Easy w (alphabet M t).src k key :=
  ((Codec.Easy.id (alphabet M t)).fst.apply (Fin.last t))

lemma test_easy (length : (input M t).len ≤ b.span 12) (hq : Q ≤ 2^b.fuel 0)
    (time : t+1 ≤ b.fuel 0) :
    SumProductProof.Test b.w (input M t).env.src (b.fuel 46) (Separator.Test Q) := by
  let D : Source (Env (Fin M × Label M t)) := ⟨b,(input M t).env.src⟩
  have rd := Codec.Easy.id (w:=b.w) (k:=b.fuel 12) (input M t).env
  have side : port.len ≤ b.span 12 :=
    Codec.len_port.le.trans ((show 2 ≤ 4096 by decide).trans (b.wide 12))
  have view : Info D 12 (input M t) id :=
    ⟨⟨length,rd.self⟩,fun i => ⟨length,(rd.nbr i).fst⟩,fun i => ⟨side,(rd.nbr i).snd⟩⟩
  exact (test view hq (Nat.le_of_succ_le time)).test

def base (M R : ℕ) := 4096 + Nat.log 2 M + 100*Nat.log 2 R
lemma room (M R : ℕ) : 4*M+1 ≤ 2^base M R := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  apply le_trans _ (Nat.pow_le_pow_right (by decide)
    (show Nat.log 2 M + 1 + 2 ≤ base M R by unfold base; omega))
  rw [pow_add _ _ 2]
  omega
lemma parameter (M R : ℕ) : 100*R ≤ 2^base M R := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) R
  apply le_trans _ (Nat.pow_le_pow_right (by decide)
    (show Nat.log 2 R + 1 + 7 ≤ base M R by unfold base; omega))
  rw [pow_add _ _ 7]
  omega

set_option exponentiation.threshold 8192 in
theorem polynomial_partition (M R : ℕ) (h : 2 ≤ R) :
    let A := local_partition M R h
    let k := base M R ^ (4^46)
    ∃ c : Codec A.alphabet, c.Fast 0 k ∧
      (Codec.fin M).Easy 0 c.src k A.key ∧
      SumProductProof.Test 0 ((Codec.fin M).prod c).env.src k A.test := by
  let d := Budget.poly 0 (base M R) (by unfold base; omega)
  have eq : d.fuel 0 = base M R := by simp [d,Budget.poly]
  have hn : 4*M+1 ≤ 2^d.fuel 0 := eq.symm ▸ room M R
  have hq : 100*R ≤ 2^d.fuel 0 := eq.symm ▸ parameter M R
  have ht : rounds R+1 ≤ d.fuel 0 := by rw [eq]; unfold rounds batches base; omega
  have name := Recognize.fin d M (by omega)
  have len : (input M (rounds R)).len ≤ d.span 12 :=
    ((name.prod (recognize hn ht)).mono (by decide : 10 ≤ 12)).fast.len_le
  exact ⟨alphabet M (rounds R), ((recognize hn ht).mono (by decide : 9 ≤ 46)).fast,
    key_easy, test_easy len hq ht⟩

end SumProductProof.Separator.Fast

end

