import MenuLayers

/- Chapter 7. Each visible price chooses an extension and a positive change of units. Use a single common grading of the power sums for all prices. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

structure Stretch {S R : Type} (i : S → R) where
  z : Tariff S → Tariff R
  s : Tariff S → ℝ
  pos : ∀ q, 0 < s q
  scale : ∀ q, (z q).pull i = q.scale (s q) (pos q).le
  μ : Tariff S → ℝ
  nn : ∀ q, 0 ≤ μ q
  γ : ℝ
  damp : 0 ≤ γ

open Menu
open scoped Pointwise
variable {S R : Type} {i : S → R} {g : Stretch i}
    {A B : Menu R} {C D : Menu S} {a b : ℝ} {n m : ℕ}

def Backed (g : Stretch i) (A : Menu R) (C : Menu S) (a : ℝ) (n : ℕ) :=
  ∀ x ∈ A.val, Shred g.z g.μ g.γ x (fun q => g.s q * q C) a n

namespace Backed

lemma weaken (h : Backed g A C a n) (u : ∀ q : Tariff S, q C ≤ q D)
    (e : a ≤ b) (k : m ≤ n) : Backed g A D b m := fun x hx =>
  (h x hx).mono (fun q => mul_le_mul_of_nonneg_left (u q) (g.pos q).le) e k

lemma mul (h : Backed g A C a n) (v : Backed g B D b m) :
    Backed g (A*B) (C*D) (a+b) (n+m) := by
  intro x hx
  obtain ⟨y,e,z,f,rfl⟩ := mem_mul.mp hx
  refine ((h _ e).mul (v _ f)).mono ?_ le_rfl le_rfl
  intro q
  simp only [Pi.add_apply,q.times,mul_add,le_refl]

lemma alt (h : Backed g A C a n) (v : Backed g B D b m) :
    Backed g (Menu.alt A B) (Menu.alt C D) (max a b) (min n m) := by
  intro x hx
  rcases Finset.mem_union.mp hx with t|t
  · exact h.weaken (fun q => by rw [q.either]; exact le_max_left ..)
      (le_max_left ..) (min_le_left ..) x t
  exact v.weaken (fun q => by rw [q.either]; exact le_max_right ..)
    (le_max_right ..) (min_le_right ..) x t

lemma one : Backed g 1 1 0 0 := by
  intro x hx
  simp only [mem_one.mp hx,Tariff.neutral,mul_zero]
  exact Shred.one

lemma power (h : Backed g A C a n) (k : ℕ) :
    Backed g (A^k) (C^k) (k*a) (k*n) := by
  induction k with
  | zero => simpa only [pow_zero,Nat.cast_zero,zero_mul] using (one (g:=g))
  | succ k ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,Nat.succ_mul,add_mul,one_mul]
    exact ih.mul h

lemma sent (g : Stretch i) (h : C.Limited a) (k : ℕ) :
    Backed g (Menu.send i (C^k)) (C^k) (k*a) 0 := by
  intro x hx
  refine (Shred.sent (w:=g.z) (μ:=g.μ) (γ:=g.γ) i h hx).mono ?_ le_rfl le_rfl
  intro q
  rw [g.scale,Tariff.scale_at,q.power,mul_left_comm]

end Backed

end Ledger

end

