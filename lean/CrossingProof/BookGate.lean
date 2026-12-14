import CrossingProof.Gates

/- Chapter 8. §8.5. A circuit book records predecessor names and one truth table for each gate. Name zero need not be available as an input. Both constants have names. -/
set_option autoImplicit false
set_option maxHeartbeats 1620000
noncomputable section
open Classical
namespace SumProductProof.CircuitBook

variable {I J σ τ : Type} {k q w : ℕ}

abbrev Link (I : Type) (k : ℕ) := I ⊕ (Fin k ⊕ Bool)
abbrev Read (q : ℕ) := Fin q → Bool

def fetch (x : I → Bool) (y : Fin k → Bool) : Link I k → Bool :=
  Sum.elim x (Sum.elim y id)

structure Book (I : Type) (k q : ℕ) where
  pred : Fin k → Fin q → Link I k
  fn : Fin k → Read q → Bool

def Book.Check (b : Book I k q) (x : I → Bool) (y : Fin k → Bool) :=
  ∀ i, b.fn i (fun j => fetch x y (b.pred i j)) = y i

def blank (I : Type) (k q : ℕ) : Book I k q where
  pred _ _ := .inr (.inr false)
  fn _ _ := false

lemma blank_check (x : I → Bool) (y : Fin k → Bool) :
    (blank I k q).Check x y ↔ (fun _ => false) = y :=
  ⟨fun h => funext h,by rintro rfl _; rfl⟩

def carry : Link (Option I) k → Link I (k+1)
  | .inl none => .inr (.inl 0)
  | .inl (some i) => .inl i
  | .inr (.inl i) => .inr (.inl i.succ)
  | .inr (.inr b) => .inr (.inr b)

lemma carry_fetch (x : I → Bool) (y : Fin (k+1) → Bool) (j : Link (Option I) k) :
    fetch x y (carry j) =
      fetch (fun i : Option I => i.elim (y 0) x) (fun t : Fin k => y t.succ) j := by
  rcases j with (_|v) | (a|b) <;> rfl

def inlet : I ⊕ Bool → Link I (k+1) := Sum.elim Sum.inl (fun b => .inr (.inr b))

def addGate (p : Fin q → I ⊕ Bool) (g : Read q → Bool) (b : Book (Option I) k q) :
    Book I (k+1) q where
  pred := Fin.cons (fun j => inlet (p j)) (fun i j => carry (b.pred i j))
  fn := Fin.cons g b.fn

lemma add_check (x : I → Bool) (y : Fin (k+1) → Bool)
    (p : Fin q → I ⊕ Bool) (g : Read q → Bool) (b : Book (Option I) k q) :
    (addGate p g b).Check x y ↔
      g (fun j => Sum.elim x id (p j)) = y 0 ∧
      b.Check (fun i : Option I => i.elim (y 0) x) (fun i : Fin k => y i.succ) := by
  have inp (a : I ⊕ Bool) : fetch x y (inlet a) = Sum.elim x id a := by cases a <;> rfl
  rw [Book.Check,Fin.forall_fin_succ]
  simp only [addGate,Fin.cons_zero,Fin.cons_succ,inp,carry_fetch,Book.Check]

end SumProductProof.CircuitBook

end

