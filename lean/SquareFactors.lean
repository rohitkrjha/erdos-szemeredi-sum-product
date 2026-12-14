import SquareNetwork

/- Contracting the four wires and separating a rational kernel into four local factors. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Square
noncomputable section
open Classical
open Real (log exp)

open Dyad Menu Filter
open scoped Pointwise
variable {X Y Z K : Type} {w u v m n i j c b : ℕ}

abbrev Duo (w : ℕ) := (Label w × Label w) × (Label w × Label w)
abbrev Wires (u v : ℕ) := Duo u × Duo v
abbrev pair (a b c d : Site) (w : ℕ) : Pack Site :=
  (Pack.line a b (Label w)).pair (Pack.line c d (Label w))
abbrev supply (u v : ℕ) : Pack Site :=
  (pair 0 1 2 3 u).pair (pair 1 2 0 3 v)
def setFour (i j : Label u) (a b : Label v) : Wires u v := (((i,i),(j,j)),((a,a),(b,b)))

lemma collapse (f : Wires u v → ℚ) :
    (∑ x : Wires u v, (supply u v).rat x * f x) =
    ∑ i, ∑ j, ∑ a, ∑ b, f (setFour i j a b) := by
  change (∑ x : Wires u v, ((wire (Label u) ℤ x.1.1 * wire (Label u) ℤ x.1.2 *
    (wire (Label v) ℤ x.2.1 * wire (Label v) ℤ x.2.2) : ℤ) : ℚ) * f x) = _
  simp [Fintype.sum_prod_type,wire,ite_mul,mul_ite,setFour,Finset.sum_ite_irrel]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  simp

lemma factors {P : Board Site X} {f : X → ℚ} (h : P.Pure f) :
    ∃ A B C D : X → ℚ, P.At 0 A ∧ P.At 1 B ∧ P.At 2 C ∧ P.At 3 D ∧
      ∀ x, f x = A x * B x * C x * D x := by
  by_cases g : f = 0
  · exact ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ _ _ => rfl,
      fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ => by simp [g]⟩
  obtain ⟨z,hz⟩ := Function.ne_iff.mp g
  let a (s : Site) (x : X) := f (P.replace s z x)/f z
  have e (s : Site) : P.At s (a s) :=
    fun x y t => congrArg (fun w => f w / f z) (P.get_eq _ _ _ _ t)
  refine ⟨fun x => f z * a 0 x,a 1,a 2,a 3,fun x y k => congrArg (f z * ·) (e _ x y k),
    e _,e _,e _,fun x => ?_⟩
  have j : f x = f z * ∏ s, a s x := h.pieces hz _ x (by simp)
  rw [j,Fin.prod_univ_four]
  ring


end
end Ledger.Square
