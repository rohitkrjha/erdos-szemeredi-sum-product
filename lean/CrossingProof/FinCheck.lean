import CrossingProof.IntegerCost
import CrossingProof.StructuredLabels

/- Chapter 8. §8.3. Validity of finite indices, including the empty alphabet and zero-bit encodings. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

variable {n : ℕ}
lemma testBit_ofBits_fin (u : Fin n → Bool) (i : Fin n) : (Nat.ofBits u).testBit i = u i := by
  simp [i.isLt]

lemma NDigits.ofBits_iff {a : σ → Fin n → Bool} :
    NDigits w S k (fun s => Nat.ofBits (a s)) ↔ ∀ i, Bit w S k (a · i) := by
  constructor
  · exact fun h i => (h.testBit i.val).congr fun s => testBit_ofBits_fin (a s) i
  intro h i
  change Bit w S k (fun s => (Nat.ofBits (a s)).testBit i)
  by_cases e : i < n
  · exact (h ⟨i,e⟩).congr (by simp [e])
  exact (Bit.const false).congr (by intro s; simp only [Nat.testBit_ofBits]; simp [e])

namespace Codec
@[simp] lemma len_fin (m : ℕ) : (fin m).len = Nat.clog 2 m := Nat.card_fin _
lemma easy_fin_iff {x : σ → Fin m} :
    (fin m).Easy w S k x ↔ NDigits w S k (fun s => (x s).val) := by
  refine ⟨?_,fun h i => h.testBit i.val⟩
  intro h i
  by_cases e : i < Nat.clog 2 m
  · exact h ⟨i,e⟩
  exact (Bit.const false).congr fun s => (finBit_hi (x s) (not_lt.mp e)).symm

lemma Easy.fin_val {x : σ → Fin m} (h : (fin m).Easy w S k x) :
    NDigits w S k (fun s => (x s).val) := easy_fin_iff.mp h

lemma range_fin (u : Fin (Nat.clog 2 m) → Bool) :
    u ∈ Set.range (fin m).val ↔ Nat.ofBits u < m := by
  constructor
  · rintro ⟨x,rfl⟩
    change Nat.ofBits (fun i : Fin (Nat.clog 2 m) => x.val.testBit i) < m
    rw [Nat.ofBits_testBit,Nat.mod_eq_of_lt (x.isLt.trans_le (Nat.le_pow_clog (by decide) m))]
    exact x.isLt
  exact fun h => ⟨⟨_,h⟩,funext (testBit_ofBits_fin u)⟩

lemma fast_fin (m : ℕ) : (fin m).Fast w ((Nat.clog 2 m+3)*3) where
  len_le := by rw [len_fin]; omega
  test := by
    have h : NDigits w (coords (Fin (Nat.clog 2 m))) 0 Nat.ofBits :=
      NDigits.ofBits_iff.mpr fun i => .coord i
    exact (h.lt (.const (k:=0) m) _ (fun u => (Nat.ofBits_lt_two_pow u).le)
      (fun _ => Nat.le_pow_clog (by decide) m)).congr (fun u => (range_fin u).symm)
end Codec

end SumProductProof

end

