import RoundedFamily

/- Chapter 7. Separate each row into one row per value of a local index. The squared norm is conserved and the remaining sites still distinguish active inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}
variable {m l : ℕ} {B δ : ℝ} {T I X : Type} [Fintype T]
variable {S : Type} [Fintype X] [Fintype I]

def Separates (D : Finset S) (p : S → T → X → I) (f : T → X → ℝ) : Prop :=
  ∀ t x y, f t x ≠ 0 → f t y ≠ 0 → (∀ s ∈ D, p s t x = p s t y) → x = y

def splitRow (p : T → X → I) (f : T → X → ℝ) (v : T × I) (x : X) :=
  if p v.1 x = v.2 then f v.1 x else 0

omit [Fintype X] [Fintype T] [Fintype I] in
lemma Separates.split {s : S} {D : Finset S} {p : S → T → X → I} {f : T → X → ℝ}
    (h : Separates (insert s D) p f) :
    Separates D (fun r v => p r v.1) (splitRow (p s) f) := by
  rintro ⟨t,i⟩ x y hx hy g
  simp only [splitRow,ne_eq,ite_eq_right_iff,not_imp] at hx hy
  refine h t x y hx.2 hy.2 (fun r hr => ?_)
  rcases Finset.mem_insert.mp hr with rfl|a
  · exact hx.1.trans hy.1.symm
  exact g r a

lemma splits_energy (p : T → X → I) (f : T → X → ℝ) :
    ∑ v, ∑ x, (splitRow p f v x)^2 = ∑ t, ∑ x, (f t x)^2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  simp [splitRow,ite_pow]

omit [Fintype I] [Fintype T] in
lemma Separates.empty {p : S → T → X → I} {f : T → X → ℝ} (h : Separates ∅ p f) (t : T) :
    (∑ x, f t x)^2 = ∑ x, (f t x)^2 := by
  rw [sq,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : f t x = 0
  · simp [hx]
  rw [Finset.sum_eq_single x, sq]
  · exact fun y _ hy => Classical.byContradiction fun a => hy (h t y x a hx (by simp))
  simp

end Ledger.Lift

end

