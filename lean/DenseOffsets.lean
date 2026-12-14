import Mathlib

/- A dense set of possible offsets. The two transmitted labels
use opposite offsets in intervals of length 2m. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace DenseOffsets
noncomputable section
open Real (log exp sqrt)
variable {m : ℕ}

structure Code (m : ℕ) where
  J : Finset ℕ
  size : J ⊆ Finset.range m
  free : ThreeAPFree (J : Set ℕ)
  pos : Nonempty J
  large : log m - 4*√(log m) ≤ log J.card

attribute [instance] Code.pos

lemma exists_code (hm : 0 < m) : Nonempty (Code m) := by
  obtain ⟨J,hJ,hj,hf⟩ := rothNumberNat_spec m
  have hb : m * exp (-4 * √(log m)) ≤ (J.card:ℝ) := by
    rw [hj]
    exact Behrend.roth_lower_bound
  have hp : 0 < (J.card:ℝ) := lt_of_lt_of_le (by positivity) hb
  refine ⟨J,hJ,hf,(Finset.card_pos.mp (Nat.cast_pos.mp hp)).to_subtype,?_⟩
  have hl := Real.log_le_log (by positivity) hb
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp] at hl
  linarith only [hl]

namespace Code
variable (C : Code m)
lemma small (r : C.J) : (r:ℕ) < m := Finset.mem_range.mp (C.size r.property)

def plus (i : Fin m) (r : C.J) : Fin (2*m) :=
  ⟨i.val + r.val, by have := C.small r; omega⟩
def minus (i : Fin m) (r : C.J) : Fin (2*m) :=
  ⟨i.val + (m-r.val), by omega⟩

lemma read (i j : Fin m) (r : Fin 3 → C.J) :
    (C.plus i (r 0) = C.plus j (r 2) ∧ C.minus i (r 1) = C.minus j (r 2)) ↔
      i = j ∧ ∀ a b, r a = r b := by
  constructor
  · simp only [plus,minus,Fin.mk.injEq]
    rintro ⟨ha,hb⟩
    have hs := C.small (r 1)
    have ht := C.small (r 2)
    have he := C.free (r 0).property (r 2).property (r 1).property (by omega)
    have h (a : Fin 3) : r a = r 2 := by
      apply Subtype.ext
      rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl <;> omega
    exact ⟨Fin.ext (by omega),fun a b => (h a).trans (h b).symm⟩
  rintro ⟨rfl,hh⟩
  rw [hh 0 2,hh 1 2]
  exact ⟨rfl,rfl⟩

end Code

end
end DenseOffsets
