import CrossingProof.SignalDisplay

/- Chapter 8. §8.6. One row per signal, one column per gate. Columns carry the truth-table arguments, output, validity flag, two signed bits and the requested terminal. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.First

open CircuitBook
variable {α : Type} {b m q : ℕ}

abbrev Channel (q : ℕ) := Fin q ⊕ (Fin 2 ⊕ (Bool ⊕ Unit))
abbrev Cable (q : ℕ) := Channel q → Bool

def portBit : Channel q := .inr (.inr (.inl false))
def cert : Channel q := .inr (.inr (.inl true))
def answer : Channel q := .inr (.inr (.inr ()))

def price (v : Cable q) : ℤ :=
  if v (.inr (.inl 0)) then (if v (.inr (.inl 1)) then -1 else 1) else 0

lemma price_bound (v : Cable q) : |price v| ≤ 1 := by
  unfold price
  split_ifs <;> decide

lemma price_of {v : Cable q} {a : ℤ} (ha : |a| ≤ 1)
    (h : ∀ i : Fin 2, v (.inr (.inl i)) = a.testBit i) : price v = a := by
  rw [price,h,h]
  rw [abs_le] at ha
  rcases (show a = -1 ∨ a = 0 ∨ a = 1 by omega) with rfl|rfl|rfl <;> decide

lemma cables (q : ℕ) : Nat.card (Cable q) = 2^(q+5) := by
  unfold Cable Channel
  rw [Nat.card_fun]
  simp only [Nat.card_eq_fintype_card,Fintype.card_bool,
    Fintype.card_unit,Fintype.card_sum,Fintype.card_fin]

namespace Display
variable {c : Codec α} {lab : α → Fin b → Bool} {wt : α → ℤ}
    (d : Display c lab wt (m+1) q)

def query (j : Fin (m+1)) : Channel q → Link c.idx (m+1)
  | .inl i => d.book.pred j i
  | .inr (.inl i) => d.sign i
  | .inr (.inr (.inl false)) => if h : j.val < b then d.out ⟨j,h⟩ else .inr (.inr false)
  | .inr (.inr (.inl true)) => d.guard
  | .inr (.inr (.inr ())) => .inr (.inl j)

def line (a : α) : Link c.idx (m+1) → Bool := fetch (c.val a) (d.path (c.val a))
def column (a : α) (j : Fin (m+1)) : Cable q := d.line a ∘ d.query j

def cell (i : Link c.idx (m+1)) (j : Fin (m+1)) (u : Bool) (v : Cable q) : Prop :=
  (∀ z, i = .inr (.inr z) → u = z) ∧
  (∀ t, i = d.query j t → u = v t) ∧
  v cert = true ∧ d.book.fn j (fun l => v (.inl l)) = v answer

lemma line_inj : Function.Injective d.line :=
  fun _ _ h => c.inj (funext fun i => congrFun h (.inl i))

lemma valid_cell (a : α) (i) (j) : d.cell i j (d.line a i) (d.column a j) := by
  refine ⟨?_,?_,(d.valid _).mpr ⟨a,rfl⟩,(d.unique _ _ |>.mpr rfl) j⟩
  · rintro z rfl
    rfl
  · rintro t rfl
    rfl

lemma column_price (hu : ∀ a, |wt a| ≤ 1) (a : α) (j) : price (d.column a j) = wt a :=
  price_of (hu a) (fun i => d.gives i a)

lemma column_bit (hb : b ≤ m+1) (a : α) (i : Fin b) :
    d.column a (Fin.castLE hb i) portBit = lab a i := by
  simp only [column,Function.comp_apply,portBit,query,Fin.val_castLE,i.isLt,dite_eq_left]
  exact d.shows i a

end Display

end SumProductProof.First

end

