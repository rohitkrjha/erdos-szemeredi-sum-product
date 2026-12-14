import PriceCalibration
import CompleteAlternative

/- Comparison at all normalized prices gives a uniform one-unit loss on arbitrary powers. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Arbiter
noncomputable section
open Classical
open Real (log exp)

variable {A : Type*} [CommMonoid A] {J : A → A → A} {r : A → A → Prop}
    {a b x y u v : A}

namespace RealRule
variable {p : A → ℝ} (t : RealRule J r u p)
include t

lemma restrict {q : A → A → Prop} (h : q ≤ r) : RealRule J q u p :=
  { t with order := fun k => t.order (h _ _ k) }

lemma neutral : p 1 = 0 := by simpa using t.times 1 1

lemma power (x : A) (n : ℕ) : p (x^n) = n * p x := by
  induction n with
  | zero => simp [t.neutral]
  | succ n ih => rw [pow_succ,t.times,ih,Nat.cast_succ,add_mul,one_mul]

lemma cap {n : ℕ} (h : r x (u^n)) : p x ≤ n := by
  simpa only [t.power,t.unit,mul_one] using t.order h
end RealRule

lemma strict_unit (s : Rules J r) (e : UnitRules r u) (h : ¬ r a b) : ¬ r u 1 := by
  intro f
  obtain ⟨k,q⟩ := e.cap a
  have g := s.power f k
  rw [one_pow] at g
  exact h (s.pass q (s.pass g (e.one b)))

theorem separate (s : Rules J r) (e : UnitRules r u)
    (h : ∀ p, RealRule J r u p → p a ≤ p b) (m : ℕ) :
    close r (a^m) (b^m*u) := by
  by_contra k
  obtain ⟨p,w,d,c,l,z⟩ := linearly_extend s.closed (close_stable _) k
  have g : r ≤ p := fun _ _ q => w _ _ (s.into q)
  have e' := e.more g
  have t : Ordered J p u := ⟨d,e',c,l,strict_unit d e' z⟩
  have f := t.price.restrict g
  have q := t.price.order ((l _ _).resolve_left z)
  rw [f.times,f.unit,f.power,f.power] at q
  linarith only [q,mul_le_mul_of_nonneg_left (h _ f) (Nat.cast_nonneg (α:=ℝ) m)]

lemma repeat_close (s : Rules J r) {x y z : A} (h : r (x*z) (y*z))
    (n : ℕ) : r (x^n*z) (y^n*z) := by
  induction n with
  | zero => simpa using s.same z
  | succ n ih =>
    rw [pow_succ,pow_succ, mul_assoc, mul_assoc]
    exact s.pass (s.left _ h) (by simpa only [mul_assoc,mul_comm z y] using s.put y ih)

theorem release (s : Rules J r) (e : UnitRules r u)
    (h : ∀ p, RealRule J r u p → p a ≤ p b) (m : ℕ) :
    ∃ L : ℕ, ∀ n : ℕ, r (a^(m*n)) (b^(m*n)*u^(n+L)) := by
  obtain ⟨z,q⟩ := separate s e h m
  obtain ⟨L,f⟩ := e.cap z
  refine ⟨L,fun n => ?_⟩
  rw [pow_mul,pow_mul,pow_add,← mul_assoc,← mul_pow]
  exact s.pass (by simpa using s.left ((a^m)^n) (e.one z))
    (s.pass (repeat_close s q n) (s.left _ f))


end
end Arbiter
