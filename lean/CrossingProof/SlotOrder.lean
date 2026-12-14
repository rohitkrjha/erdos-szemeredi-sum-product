import CrossingProof.SlotCounts

/- Chapter 8. §8.5. Identify a global position with a processor and a local slot in that order. Projection to the high bits gives the processor. Flattening preserves sums and products. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable {s : Scale} {b h : ℕ} {α : Type}

abbrev blockCodec (h : ℕ) (c : Codec α) : Codec (Block h α) := pi fun _ => c

lemma high_bit (i : Pos b) {t : ℕ} (u : b ≤ t) : i.val.testBit t = false :=
  Nat.testBit_lt_two_pow (i.isLt.trans_le (Nat.pow_le_pow_right (by decide) u))

lemma pos_ext {i j : Pos b} (a : ∀ t, t < b → i.val.testBit t = j.val.testBit t) : i = j := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases v : t < b
  · exact a _ v
  rw [high_bit i (not_lt.mp v),high_bit j (not_lt.mp v)]

def site (s : Scale) : s.pid ≃ Pos s.L where
  toFun p := ⟨Nat.ofBits p,Nat.ofBits_lt_two_pow _⟩
  invFun i j := i.val.testBit j.val
  left_inv p := funext (testBit_ofBits_fin p)
  right_inv i := Fin.ext (by
    change Nat.ofBits (fun j : Fin s.L => i.val.testBit j) = _
    rw [Nat.ofBits_testBit,Nat.mod_eq_of_lt i.isLt])

lemma site_bit (p : s.pid) (j : ℕ) (u : j < s.L) :
    (site s p).val.testBit j = p ⟨j,u⟩ := testBit_ofBits_fin p ⟨j,u⟩

def slot (s : Scale) (h : ℕ) : s.pid × Pos h ≃ Pos (s.L+h) :=
  (((site s).prodCongr (.refl _)).trans finProdFinEquiv).trans (finCongr (pow_add ..).symm)

lemma slot_val (p : s.pid) (i : Pos h) :
    (slot s h (p,i)).val = 2^h*(site s p).val + i.val := by rw [add_comm _ i.val]; rfl

def flatten (s : Scale) (h : ℕ) : (s.pid → Block h α) ≃ Block (s.L+h) α :=
  (Equiv.curry ..).symm.trans ((slot s h).arrowCongr (.refl _))

@[simp] lemma flatten_slot (v : s.pid → Block h α) (p : s.pid) (j : Pos h) :
    flatten s h v (slot s h (p,j)) = v p j :=
  congrFun (congrFun ((flatten s h).symm_apply_apply v) p) j

@[to_additive] lemma prod_flatten {M : Type*} [CommMonoid M] (v : s.pid → Block h α) (f : α → M) :
    ∏ i, f (flatten s h v i) = ∏ p, ∏ j, f (v p j) := by
  rw [← (slot s h).prod_comp,Fintype.prod_prod_type]
  simp only [flatten_slot]

lemma bit_slot {σ : Type} {w k : ℕ} {S : Signals σ}
    {p : σ → s.pid} (a : s.pidCodec.Easy w S k p) (i : Pos h) (j : ℕ) :
    Bit w S k (fun t => (slot s h (p t,i)).val.testBit j) := by
  simp only [slot_val,Nat.testBit_two_pow_mul_add _ i.isLt]
  by_cases v : j < h
  · simp only [ite_eq_left v]
    exact .const _
  simp only [ite_eq_right v]
  by_cases u : j-h < s.L
  · simp only [site_bit _ _ u]
    exact a _
  simp only [high_bit _ (not_lt.mp u)]
  exact .const _

end SumProductProof.Host

end

