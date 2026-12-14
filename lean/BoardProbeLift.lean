import BoardProbeLists
import BoardMarkedWords
import IntegralCombination

/- At the target tag take the rational combination of differences.
After addition of a small multiple of the first probe the result
is integral in every entry. -/
set_option autoImplicit false
set_option maxHeartbeats 810000
namespace ProbeLift
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]
open Finset ListArrays ProbeLists Placement MarkedWords IntegralCombination

variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ Z β Λ v)
variable (i : Fin N)

def repl (i : Fin N) (j : b) (z : Cell d) : Cell d :=
  (z.1,(i,some j),z.2.2)

def adj (s : b → ℚ) (z : Cell d) : ℚ :=
  if z.2.1 = (i,none) then
    ((tile (left d) (right d) (matrix d i) z.1 : ℤ) : ℚ) *
    ∑ j, s j * ((d.S i (some j) z.2.2.2 z.2.2.1 : ℚ) -
      (d.S i none z.2.2.2 z.2.2.1 : ℚ))
  else 0

def choice (g t : ℝ) (s : b → ℚ) : LocalChoice (disp d g t) (M t)
    (Int.cast ∘ old d (i.val+1)) (Int.cast ∘ old d i.val) (adj d i s) b where
  old z := if z.2.1.1.val < i.val then 1 else 0
  read := repl d i
  weight j z := if z.2.1 = (i,none) then -s j else 0
  atOld := by intro x y e;dsimp only;rw [e.2.1 rfl]
  atWeight := by intro j x y e;dsimp only;rw [e.2.1 rfl]
  atRead := by
    intro j x y e
    exact ⟨e.1,fun _ => rfl,e.2.2⟩
  fixed := by
    intro j r h x
    exact ⟨Board.refl _ _ _,fun e => (h e).elim,Board.refl _ _ _⟩
  coefficient := by
    intro z
    by_cases hz : z.2.1.1.val < i.val
    · simp [ordinary,hz,Nat.lt_succ_of_lt hz]
    simp [ordinary,hz]
  new := by
    intro z
    by_cases hz : z.2.1 = (i,none)
    · simp only [adj,hz,ite_true,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp [ordinary,repl]
      ring
    simp [adj,hz]

omit F in
lemma integral {g : b → ℕ} {e : ℕ} (c : Coeff g e)
    (h : ∀ j u w, (g j:ℤ)^e ∣ d.S i (some j) u w) (x : Cell d) :
    ∃ t : ℤ, (denom g e:ℚ)⁻¹ * (target d i x:ℚ) + adj d i c.a x = t := by
  by_cases hx : x.2.1 = (i,none)
  · obtain ⟨z,hz⟩ := c.project (d.S i none x.2.2.2 x.2.2.1)
      (fun j => d.S i (some j) x.2.2.2 x.2.2.1) (fun j => h j _ _)
    refine ⟨tile (left d) (right d) (matrix d i) x.1 * z,?_⟩
    simp only [distinguished,adj,hx,ite_true,Int.cast_mul,← hz]
    ring
  exact ⟨0,by simp [distinguished,adj,hx]⟩

end
end ProbeLift
