import CrossingProof.SeatBounds
import CrossingProof.SlotCounts

/- Chapter 8. §8.5. All post types share one ordered record type, with the address compared first. The threshold is read from the address. Only a single run can contain a given address. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable (s : Scale)

structure Letter where
  addr : Addr s
  amt : Amt s

def letterEquiv : Letter s ≃ Addr s × Amt s where
  toFun a := (a.addr,a.amt)
  invFun p := ⟨p.1,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev letterCodec : Codec (Letter s) :=
  ((addrCodec s).prod (amtCodec s)).equiv (letterEquiv s)
instance : Finite (Letter s) := (letterCodec s).finite_dom

abbrev Mail := Block (ch s) (Letter s)
variable {s}

def threshold : Addr s → Bool
  | .inl b => b.1
  | .inr _ => false

def limit (a : Addr s) : ℤ := (threshold a).toNat
lemma limit_nonneg (a : Addr s) : 0 ≤ limit a := Int.natCast_nonneg _
lemma limit_small (a : Addr s) : (limit a).natAbs ≤ 1 := by
  unfold limit
  cases threshold a <;> decide

def charge (a : Letter s) := postAt a.addr a.amt.val
@[simp] lemma charge_self (a : Letter s) : charge a a.addr = a.amt.val :=
  ite_eq_left rfl
lemma charge_zero (a : Letter s) {d : Addr s} (h : d ≠ a.addr) : charge a d = 0 :=
  ite_eq_right h

def Fits (v : s.pid → Mail s) := ∀ d, ∑ p, ∑ j, charge (v p j) d ≤ limit d

namespace Letter
def rank (a : Letter s) :=
  toLex ((addrCodec s).encNat a.addr,(amtCodec s).encNat a.amt)

instance : LinearOrder (Letter s) := LinearOrder.lift' rank (by
  intro a b e
  obtain ⟨p,q⟩ := Prod.mk.inj (toLex.injective e)
  exact (letterEquiv s).injective (Prod.ext ((addrCodec s).encNat.injective p)
    ((amtCodec s).encNat.injective q)))

lemma mono {a b : Letter s} (h : a ≤ b) :
    (addrCodec s).encNat a.addr ≤ (addrCodec s).encNat b.addr :=
  Prod.Lex.monotone_fst a.rank b.rank h

lemma addr_middle {a b c : Letter s} (u : a ≤ b) (v : b ≤ c) (e : a.addr = c.addr) :
    a.addr = b.addr :=
  (addrCodec s).encNat.injective (le_antisymm (mono u) (by rw [e]; exact mono v))
end Letter

lemma easy_letter_iff {σ : Type} {w k : ℕ} {D : Signals σ} {x : σ → Letter s} :
    (letterCodec s).Easy w D k x ↔ (addrCodec s).Easy w D k (fun t => (x t).addr) ∧
      (amtCodec s).Easy w D k (fun t => (x t).amt) := easy_prod_iff

lemma fast_letter (s : Scale) [s.Ample] (w : ℕ) :
    (letterCodec s).Fast w (s.B 1000100) :=
  (((fast_addr s w).prod (fast_amt s w)).equiv _).mono (by polycost s)

lemma test_letter_le [s.Ample] {σ : Type} {w : ℕ} {D : Signals σ} {x y : σ → Letter s}
    (a : (letterCodec s).Easy w D 1 x) (b : (letterCodec s).Easy w D 1 y) :
    Test w D (s.B 1100000) (fun t => x t ≤ y t) := by
  obtain ⟨p,r⟩ := easy_letter_iff.mp a
  obtain ⟨q,t⟩ := easy_letter_iff.mp b
  have u := (fast_addr s w).len_le
  have v := (fast_amt s w).len_le
  refine (((p.order_lt q).or ((p.eq q).and (r.order_le t))).congr ?_).mono (by polycost s)
  intro j
  change _ ↔ (x j).rank ≤ (y j).rank
  rw [Prod.Lex.le_iff]
  simp only [Letter.rank,ofLex_toLex,EmbeddingLike.apply_eq_iff_eq]
  rfl

end SumProductProof.Host

end

