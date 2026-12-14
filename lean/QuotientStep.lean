import Mathlib

/- Reducing the order of a function under an iterated derivation.
The numerator of the derivative of a quotient lowers the order strictly. -/
set_option autoImplicit false
set_option maxHeartbeats 380000
namespace QuotientStep
noncomputable section
open Function

variable {R : Type} [CommRing R] {D E L : R → R} {f h : R} {p n : ℕ}

structure Leibniz (D : R → R) : Prop where
  zero : D 0 = 0
  sub : ∀ x y, D (x-y) = D x - D y
  mul : ∀ x y, D (x*y) = x*D y + D x*y

def bracket (D : R → R) (h f : R) := h * D f - D h * f

lemma Leibniz.kill (hL : Leibniz L) (hd : Leibniz D) (hD : Function.Commute L D)
    (hh : L h = 0) (hf : L f = 0) : L (bracket D h f) = 0 := by
  rw [bracket,hL.sub,hL.mul,hL.mul,hD _,hD _,hh,hf,hd.zero]
  simp

lemma Leibniz.lower (hE : Leibniz E) (hd : Leibniz D) (hD : Function.Commute E D) (hh : E h = 0)
    (hn : E^[n] f = h) : E^[n] (bracket D h f) = 0 := by
  have he (r : ℕ) : E^[r] (bracket D h f) = bracket D h (E^[r] f) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [iterate_succ_apply',ih,iterate_succ_apply',bracket,bracket,hE.sub,hE.mul,hE.mul,
        hD _,hD _,hh,hd.zero]
      simp
  rw [he,hn,bracket,mul_comm,sub_self]

variable [IsDomain R]

lemma Leibniz.ratio (hD : Leibniz D) (hh : h ≠ 0) (h₁ : h * D f = D h * f)
    (n : ℕ) : h * D^[n] f = D^[n] h * f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hd := congrArg D ih
    rw [hD.mul,hD.mul] at hd
    rw [iterate_succ_apply',iterate_succ_apply']
    apply mul_left_cancel₀ hh
    linear_combination h * hd - D h * ih + D^[n] h * h₁

lemma Leibniz.nonzero (hD : Leibniz D) (he : D^[p] = E) (hh : h ≠ 0)
    (hk : E h = 0) (hf : E f ≠ 0) : bracket D h f ≠ 0 := by
  intro h0
  have h1 := hD.ratio hh (sub_eq_zero.mp h0) p
  rw [he,hk,zero_mul] at h1
  exact mul_ne_zero hh hf h1

omit [IsDomain R] in
lemma maximal (hf : f ≠ 0) (h0 : E^[n+1] f = 0) :
    ∃ r ≤ n, E^[r] f ≠ 0 ∧ E (E^[r] f) = 0 := by
  induction n with
  | zero => exact ⟨0,le_rfl,hf,h0⟩
  | succ n ih =>
    by_cases h : E^[n+1] f = 0
    · obtain ⟨r,hr,hs⟩ := ih h
      exact ⟨r,hr.trans (Nat.le_succ n),hs⟩
    exact ⟨n+1,le_rfl,h,by rwa [iterate_succ_apply'] at h0⟩
end
end QuotientStep
