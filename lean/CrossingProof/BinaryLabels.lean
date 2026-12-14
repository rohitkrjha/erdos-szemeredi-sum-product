import CrossingProof.Gates

/- Chapter 8. §8.3. Injective binary encodings of indices, products and arrays. The length of the encoding is separate from the cost of testing legal words. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

structure Codec (α : Type) where
  idx : Type
  [finite : Finite idx]
  val : α → idx → Bool
  inj : Function.Injective val
attribute [instance] Codec.finite

namespace Codec
variable (c : Codec α)

def len := Nat.card c.idx
def ofFn (x : σ → α) : Signals σ := Set.range fun i s => c.val (x s) i
def src : Signals α := c.ofFn id
def Easy (w : ℕ) (S : Signals σ) (k : ℕ) (x : σ → α) :=
  ∀ i, Bit w S k (fun s => c.val (x s) i)

structure Fast (c : Codec α) (w k : ℕ) : Prop where
  len_le : c.len ≤ k
  test : Test w (coords c.idx) k (fun x => x ∈ Set.range c.val)

def word (I : Type) [Finite I] : Codec (I → Bool) := { idx := I, val := id, inj := Function.injective_id }

def prod (d : Codec β) : Codec (α × β) where
  idx := c.idx ⊕ d.idx
  val x := Sum.elim (c.val x.1) (d.val x.2)
  inj _ _ h := Prod.ext (c.inj (funext fun i => congrFun h (.inl i)))
    (d.inj (funext fun j => congrFun h (.inr j)))

def pi [Finite I] {B : I → Type} (d : ∀ i, Codec (B i)) : Codec (∀ i, B i) where
  idx := Σ i, (d i).idx
  val x ij := (d ij.1).val (x ij.1) ij.2
  inj _ _ e := funext fun i => (d i).inj (funext fun j => congrFun e ⟨i,j⟩)

include c in
lemma finite_dom : Finite α := Finite.of_injective c.val c.inj

lemma len_prod (d : Codec β) : (c.prod d).len = c.len+d.len := Nat.card_sum

end Codec

lemma finBit_hi {n i : ℕ} (x : Fin n) (h : Nat.clog 2 n ≤ i) :
    x.val.testBit i = false :=
  Nat.testBit_lt_two_pow (x.isLt.trans_le ((Nat.clog_le_iff_le_pow (by decide)).mp h))

def Codec.fin (m : ℕ) : Codec (Fin m) where
  idx := Fin (Nat.clog 2 m)
  val x i := x.val.testBit i
  inj x y e := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : i < Nat.clog 2 m
    · exact congrFun e ⟨i,h⟩
    rw [finBit_hi x (not_lt.mp h),finBit_hi y (not_lt.mp h)]

end SumProductProof

end

