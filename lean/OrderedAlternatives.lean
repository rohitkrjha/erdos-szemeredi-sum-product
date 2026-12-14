import Mathlib

/- Ordered alternatives. Keep cancellation separate from the underlying comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Arbiter
noncomputable section
open Classical
open Real (log exp)

variable {A : Type*} [CommMonoid A]

structure Rules (join : A → A → A) (r : A → A → Prop) : Prop where
  same (x : A) : r x x
  pass {x y z : A} : r x y → r y z → r x z
  put {x y : A} (z : A) : r x y → r (x*z) (y*z)
  cases (x y z w : A) : r (join x y * z) w ↔ r (x*z) w ∧ r (y*z) w

def Stable (r : A → A → Prop) : Prop :=
  ∀ {x y z : A}, r (x*z) (y*z) → r x y

def close (r : A → A → Prop) (x y : A) : Prop := ∃ z, r (x*z) (y*z)

def Signed (r : A → A → Prop) (u v x y : A) : Prop :=
  ∃ n : ℕ, r (x*u^n) (y*v^n)

variable {r : A → A → Prop} {J : A → A → A}
namespace Rules
variable (s : Rules J r)
include s

lemma left {x y : A} (z : A) (h : r x y) : r (z*x) (z*y) := by
  simpa only [mul_comm z] using s.put z h

lemma mul {a b x y : A} (hab : r a b) (hx : r x y) : r (a*x) (b*y) :=
  s.pass (s.put x hab) (s.left b hx)

lemma power {a b : A} (h : r a b) (n : ℕ) : r (a^n) (b^n) := by
  induction n with
  | zero => simpa using s.same 1
  | succ n ih => simpa [pow_succ] using s.mul ih h

lemma sup (x y w : A) : r (J x y) w ↔ r x w ∧ r y w := by
  simpa using s.cases x y 1 w

lemma first (x y : A) : r x (J x y) :=
  ((s.sup x y _).mp (s.same _)).1

lemma second (x y : A) : r y (J x y) :=
  ((s.sup x y _).mp (s.same _)).2

lemma into {x y : A} (h : r x y) : close r x y := ⟨1,s.put 1 h⟩

lemma extend (x y z : A) {u : A} (h : r (x*u) (y*u)) :
    r (x*(u*z)) (y*(u*z)) := by simpa only [mul_assoc] using s.put z h

lemma closed : Rules J (close r) where
  same x := s.into (s.same x)
  pass := by
    rintro x y z ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u*v,s.pass (s.extend _ _ v hu) (by rw [mul_comm u v]; exact s.extend _ _ u hv)⟩
  put := by
    rintro x y z ⟨u,h⟩
    refine ⟨u,?_⟩
    simpa only [mul_right_comm _ u z] using s.put z h
  cases := by
    intro x y z w
    constructor
    · rintro ⟨d,h⟩
      rw [mul_assoc,s.cases,← mul_assoc,← mul_assoc] at h
      exact ⟨⟨d,h.1⟩,⟨d,h.2⟩⟩
    rintro ⟨⟨u,h⟩,⟨v,k⟩⟩
    refine ⟨u*v,?_⟩
    rw [mul_assoc,s.cases,← mul_assoc x z (u*v),← mul_assoc y z (u*v)]
    exact ⟨s.extend _ _ v h,by rw [mul_comm u v]; exact s.extend _ _ u k⟩
end Rules

lemma close_stable (r : A → A → Prop) : Stable (close r) := by
  rintro x y z ⟨u,h⟩
  exact ⟨z*u, by simpa only [mul_assoc] using h⟩


end
end Arbiter
