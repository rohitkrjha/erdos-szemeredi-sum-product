import CopyingFace
import DegenerationBound

/- Identifying the constant coefficient as the copied pair of diagonals. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Copy
noncomputable section
open Classical
open Real (log exp)

variable {S I J : Type} [Fintype I] {q : ℕ}

variable (e : I → J) (o : I)

abbrev Out (I J : Type) (q : ℕ) := (Option J → Fin q) × (I → Fin q)
def old (a : Out I J q) := fun j => a.1 (some j)
def parts (e : I → J) (a : Out I J q) : Cell I q := (old a ∘ e,a.2,a.1 none)

def coeff (a : Out I J q) : ℚ :=
  shared J (Fin q) ℚ (old a) * if rule o (parts e a) = 0 then 1 else 0

def level (a : Out I J q) := (weight o (parts e a)).toNat

lemma rules (a : Out I J q) (b : coeff e o a ≠ 0) :
    (∀ i j, old a i = old a j) ∧ rule o (parts e a) = 0 := by
  unfold coeff shared at b
  split_ifs at b <;> simp_all
  assumption

lemma first (a : Out I J q) :
    shared (Option J) (Fin q) ℚ a.1 * shared I (Fin q) ℚ a.2 =
      coeff e o a * if level e o a = 0 then 1 else 0 := by
  have k : ((∀ i j, a.1 i = a.1 j) ∧ ∀ i j, a.2 i = a.2 j) ↔
      ((∀ i j, old a i = old a j) ∧ rule o (parts e a) = 0) ∧ level e o a = 0 := by
    constructor
    · rintro ⟨h,v⟩
      obtain ⟨d,w⟩ := face_zero (a:=parts e a) o (fun _ => h _ _) (h _ _) (fun _ => v _ _)
      exact ⟨⟨fun _ _ => h _ _,d⟩,by simp [level,w]⟩
    rintro ⟨⟨h,d⟩,w⟩
    have g := exact_face (a:=parts e a) o (fun _ => h _ _) d (Int.toNat_eq_zero.mp w)
    have l (i : Option J) : a.1 i = old a (e o) := by
      cases i with
      | none => exact g.1
      | some j => exact h _ _
    exact ⟨fun i j => (l i).trans (l j).symm,fun i j => (g.2 i).trans (g.2 j).symm⟩
  simp only [coeff,shared,ite_mul,one_mul,zero_mul,← ite_and,k]


end
end Ledger.Copy
