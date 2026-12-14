import CrossingProof.FinCheck

/- Chapter 8. §8.5. Signed fields store the low n + 2 bits. The closed range includes both endpoints ±2^n. -/
set_option autoImplicit false
set_option maxHeartbeats 1130000
noncomputable section
open Classical
namespace SumProductProof.Codec

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

abbrev Signed (n : ℕ) := {z : ℤ // z.natAbs ≤ 2^n}
variable {n : ℕ}

private lemma unique_signed (a b : ℤ) (sign : decide (a < 0) = decide (b < 0))
    (bits : ∀ i, a.testBit i = b.testBit i) : a = b := by
  have sg := decide_eq_decide.mp sign
  cases a <;> cases b
  · exact congrArg _ (Nat.eq_of_testBit_eq bits)
  · exact False.elim (not_lt_of_ge (Int.natCast_nonneg _) (sg.mpr (Int.negSucc_lt_zero _)))
  · exact False.elim (not_lt_of_ge (Int.natCast_nonneg _) (sg.mp (Int.negSucc_lt_zero _)))
  · exact congrArg Int.negSucc (Nat.eq_of_testBit_eq (by simpa [Int.testBit] using bits))

def signed (n : ℕ) : Codec (Signed n) where
  idx := Fin (n+2)
  val a i := a.val.testBit i
  inj a b e := by
    apply Subtype.ext
    have same : a.val.testBit (n+1) = b.val.testBit (n+1) := congrFun e ⟨n+1,by omega⟩
    rw [testBit_hi a.property (by omega),testBit_hi b.property (by omega)] at same
    apply unique_signed _ _ same
    intro i
    by_cases hi : i < n+2
    · exact congrFun e ⟨i,hi⟩
    rw [testBit_hi a.property (by omega),testBit_hi b.property (by omega),same]

@[simp] lemma len_signed (n : ℕ) : (signed n).len = n+2 := Nat.card_fin _

lemma easy_signed_iff {u : σ → Signed n} :
    (signed n).Easy w S k u ↔ Digits w S k (fun s => (u s).val) :=
  ⟨fun h => .of_small (fun i hi => h ⟨i,hi⟩) (fun s => (u s).property),fun h i => h i.val⟩
lemma Easy.signed_val {u : σ → Signed n} (h : (signed n).Easy w S k u) :
    Digits w S k (fun s => (u s).val) := easy_signed_iff.mp h

lemma range_signed (u : Fin (n+2) → Bool) :
    u ∈ Set.range (signed n).val ↔
      Nat.ofBits u ≤ 2^n ∨ Nat.ofBits (fun i => !(u i)) < 2^n := by
  have up : (2:ℕ)^n < 2^(n+2) := Nat.pow_lt_pow_right (by decide) (by omega)
  constructor
  · rintro ⟨⟨a|a,ha⟩,rfl⟩
    · left
      change Nat.ofBits (fun i : Fin (n+2) => a.testBit i) ≤ 2^n
      rwa [Nat.ofBits_testBit,Nat.mod_eq_of_lt ((show a ≤ 2^n from ha).trans_lt up)]
    · right
      change a+1 ≤ 2^n at ha
      change Nat.ofBits (fun i : Fin (n+2) => !((Int.negSucc a).testBit i)) < 2^n
      simpa only [Int.testBit,Bool.not_not,Nat.ofBits_testBit,Nat.mod_eq_of_lt (show a < 2^(n+2) by omega)] using
        (show a < 2^n by omega)
  · rintro (h|h)
    · exact ⟨⟨Int.ofNat _,h⟩,funext (testBit_ofBits_fin u)⟩
    · refine ⟨⟨Int.negSucc _,h⟩,funext ?_⟩
      intro (i : Fin (n+2))
      exact (congrArg Bool.not (testBit_ofBits_fin (fun j => !(u j)) i)).trans (Bool.not_not _)

lemma fast_signed (n : ℕ) : (signed n).Fast w (7*n+37) where
  len_le := by rw [len_signed]; omega
  test := by
    have a : NDigits w (coords (Fin (n+2))) 0 Nat.ofBits :=
      NDigits.ofBits_iff.mpr fun i => .coord i
    have b : NDigits w (coords (Fin (n+2))) 1 (fun u => Nat.ofBits (fun i => !(u i))) :=
      NDigits.ofBits_iff.mpr fun i => (Bit.coord (k:=0) i).not
    have h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show n ≤ n+2 by omega)
    exact (((a.le (.const (k:=0) (2^n)) (n+2) (fun _ => (Nat.ofBits_lt_two_pow _).le)
      (fun _ => h)).or (b.lt (.const (k:=0) (2^n)) (n+2)
      (fun _ => (Nat.ofBits_lt_two_pow _).le) (fun _ => h))).congr fun u =>
        (range_signed u).symm).mono (by omega)

end SumProductProof.Codec

end

