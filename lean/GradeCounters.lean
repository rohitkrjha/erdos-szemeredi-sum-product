import UnitCosts

/- Chapter 7. Count the letters of a product, retaining its length, grade and output independently of order. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

open Filter Menu Dyad
open scoped Pointwise
variable {S : Type} {A B C : Menu S} {D E : Finset (ℕ × Tile S)}
    {m n p k : ℕ} {x y : Tile S} {ε : ℝ}

abbrev Graded (S : Type) := Finset (ℕ × ℤ × Tile S)

variable {H K : Graded S} {i j : ℤ} {u : Tariff S → ℝ}

def Rated (H : Graded S) (C : Menu S) (u : Tariff S → ℝ) : Prop :=
  ∀ t ∈ H, 0 < t.1 ∧ ∀ q : Tariff S, q.tile t.2.2 ≤ t.1*q C - u q * t.2.1

inductive GWord (H : Graded S) : ℕ → ℤ → Tile S → Prop
  | nil : GWord H 0 0 1
  | atom {n : ℕ} {j : ℤ} {x : Tile S} : (n,j,x) ∈ H → GWord H n j x
  | join {m n : ℕ} {i j : ℤ} {x y : Tile S} :
      GWord H m i x → GWord H n j y → GWord H (m+n) (i+j) (x*y)

lemma GWord.mono (h : GWord H n i x) (l : H ⊆ K) : GWord K n i x := by
  induction h with
  | nil => exact .nil
  | atom a => exact .atom (l a)
  | join _ _ a b => exact .join a b

namespace Counts

def len (v : ↥H → ℕ) := ∑ a, v a * a.val.1
def grade (v : ↥H → ℕ) : ℤ := ∑ a, (v a : ℤ) * a.val.2.1
def out (v : ↥H → ℕ) : Tile S := ∏ a, a.val.2.2 ^ v a

lemma len_add (v w : ↥H → ℕ) : len (v+w) = len v + len w := by
  simp only [len,Pi.add_apply,add_mul,Finset.sum_add_distrib]

lemma grade_add (v w : ↥H → ℕ) : grade (v+w) = grade v + grade w := by
  simp only [grade,Pi.add_apply,Nat.cast_add,add_mul,Finset.sum_add_distrib]

lemma out_add (v w : ↥H → ℕ) : out (v+w) = out v * out w := by
  simp only [out,Pi.add_apply,pow_add,Finset.prod_mul_distrib]

lemma vector (h : GWord H n i x) : ∃ v : ↥H → ℕ, len v = n ∧ grade v = i ∧ out v = x := by
  induction h with
  | nil => exact ⟨0,by simp [len],by simp [grade],by simp [out]⟩
  | @atom n j x a =>
    let t : ↥H := ⟨(n,j,x),a⟩
    refine ⟨Pi.single t 1,?_,?_,?_⟩
    · simp [len, Pi.single_apply, ite_mul,t]
    · simp [grade, Pi.single_apply, apply_ite, ite_mul,t]
    · simp [out, Pi.single_apply, apply_ite,t]
  | join _ _ a b =>
    obtain ⟨v,rfl,rfl,rfl⟩ := a
    obtain ⟨w,rfl,rfl,rfl⟩ := b
    exact ⟨v+w,len_add ..,grade_add ..,out_add ..⟩

end Counts

end Ledger

end

