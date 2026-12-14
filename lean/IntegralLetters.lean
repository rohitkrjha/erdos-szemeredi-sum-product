import RationalValues
import ExpansionCost

/- An integral table representing each rational summand can always be chosen with scalar at most one. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

open Dyad
variable {X Y : Type} [Finite X] [Finite Y] {P : Board S X} {Q : Board S Y}
    {f : X → ℤ} {g : Y → ℤ} {a b c d : ℕ} {r s : ℝ}

lemma Valid.gather {I : Type} [Fintype I] {F : I → Finset (ℕ × Tile S)}
    (h : ∀ i, Valid (F i) A) : ∃ D, Valid D A ∧ ∀ i, F i ⊆ D := by
  refine ⟨Finset.univ.biUnion F,fun d k => ?_,fun i d k =>
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,k⟩⟩
  obtain ⟨i,_,g⟩ := Finset.mem_biUnion.mp k
  exact h i _ g

lemma Built.issue {w : X → ℚ} (h : Built (A^n) P w) (hn : 0 < n) :
    ∃ D, Valid D A ∧ ∃ (c : ℝ) (v : X → ℤ),
      |c| ≤ 1 ∧ Outputs D n P v ∧ ∀ i, (w i:ℝ) = c * (v i:ℝ) := by
  obtain ⟨m,v,hv,hc⟩ := clearable w
  have he (i : X) : (w i:ℝ) = (m:ℝ)⁻¹ * (v i:ℝ) := by
    have k := congrArg (fun q : ℚ => (q:ℝ)) (hc i)
    simp only [Rat.cast_intCast,Rat.cast_mul,Rat.cast_natCast] at k
    rw [k,inv_mul_cancel_left₀ (by positivity : (m:ℝ) ≠ 0)]
  have hl : |(m:ℝ)⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hv)
  by_cases z : v = 0
  · exact ⟨∅,fun d k => (Finset.notMem_empty d k).elim,(m:ℝ)⁻¹,v,hl,
      by rw [z];exact Outputs.zero ∅ n P,he⟩
  let U : Pack S := ⟨X,P,v,z⟩
  have kg : Built (A^n) U.B U.rat := by
    have e : U.rat = fun i => (m:ℚ) * w i := funext hc
    rw [e]
    exact h.scale _
  let d := (n,Tile.make U)
  refine ⟨{d},?_,(m:ℝ)⁻¹,v,hl,fun _ => Word.take (Finset.mem_singleton.mpr rfl),he⟩
  intro t ht
  rw [Finset.mem_singleton.mp ht]
  exact ⟨hn,Built.pack.mp kg⟩

end
end Ledger
