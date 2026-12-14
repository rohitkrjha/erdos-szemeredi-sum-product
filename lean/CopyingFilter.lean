import CopyingPenalty
import EqualityFilter

/- Implementation by products of local factors and a single equality constraint. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Copy
noncomputable section
open Classical
open Real (log exp)

variable {S I J : Type} [Fintype I] {q : ℕ}

omit [Fintype I] in
lemma const_mul {X : Type} {P : Board S X} {f : X → ℤ} (c : ℤ) (h : P.LocalWeight f) :
    P.LocalWeight (fun x => c * f x) := by
  intro s x y
  rw [← mul_add,← mul_add,h s x y]

lemma local_weight (u : I → S) (z : S) (q : ℕ) (o : I) :
    (panel u z q).LocalWeight (weight o) := by
  unfold weight variance
  apply Board.LocalWeight.add
  · apply const_mul
    apply Board.LocalWeight.sub
    · apply Board.LocalWeight.sub
      · apply Board.At.weight (s:=z)
        intro a b h
        simp only [h.2.2 rfl]
      apply Board.At.weight (s:=u o)
      intro a b h
      simp only [h.1 o rfl]
    apply const_mul
    apply Board.LocalWeight.sub
    · apply Board.LocalWeight.sum
      intro i
      apply Board.At.weight (s:=u i)
      intro a b h
      simp only [h.1 i rfl,h.2.1 i rfl]
    apply Board.At.weight (s:=u o)
    intro a b h
    simp only [h.1 o rfl,h.2.1 o rfl]
  apply Board.LocalWeight.sub
  · apply Board.LocalWeight.sum
    intro i
    apply Board.At.weight (s:=u i)
    intro a b h
    simp only [h.2.1 i rfl]
  apply Board.At.weight (s:=u o)
  intro a b h
  simp only [h.2.1 o rfl]

abbrev Label (I : Type) [Fintype I] (q : ℕ) := Fin (2*limit I q+1)

lemma filter (u : I → S) (z : S) (q : ℕ) (o : I) {r : ℚ} (hr : 0 < r) :
    (Board.shared (more u z) (Label I q)).Res (shared (Option I) (Label I q) ℚ)
      (panel u z q) (fun x => (if rule o x = 0 then 1 else 0) * r ^ weight o x) :=
  ((local_rule u z q o).filter (supp u z q) (bounds o)).weight (local_weight u z q o) hr


end
end Ledger.Copy
