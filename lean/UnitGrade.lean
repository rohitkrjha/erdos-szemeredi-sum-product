import OrderedAlternatives

/- Measure an object against powers of an order unit. Rational lower and upper bounds suffice. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Arbiter
noncomputable section
open Classical
open Real (log exp)

variable {A : Type*} [CommMonoid A] {J : A → A → A} {r : A → A → Prop}
    {a b x y u v : A}

structure UnitRules (r : A → A → Prop) (u : A) : Prop where
  one (x : A) : r 1 x
  cap (x : A) : ∃ n : ℕ, r x (u^n)

lemma UnitRules.more (h : UnitRules r u) {p : A → A → Prop} (hp : r ≤ p) :
    UnitRules p u where
  one x := hp _ _ (h.one x)
  cap x := by
    obtain ⟨m,k⟩ := h.cap x
    exact ⟨m,hp _ _ k⟩

structure Ordered (J : A → A → A) (r : A → A → Prop) (u : A) : Prop
    extends Rules J r, UnitRules r u where
  stable : Stable r
  linear (x y : A) : r x y ∨ r y x
  strict : ¬ r u 1

def below (r : A → A → Prop) (u x : A) : Set ℝ :=
  {a | ∃ m n : ℕ, 0 < n ∧ r (u^m) (x^n) ∧ a = (m:ℝ)/n}

def grade (r : A → A → Prop) (u x : A) := sSup (below r u x)

namespace Ordered
variable (s : Ordered J r u)
include s

lemma mono_pow (x : A) {m n : ℕ} (h : m ≤ n) : r (x^m) (x^n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  simpa [pow_add] using s.left (x^m) (s.one (x^k))

lemma pow_bound {m n : ℕ} (h : r (u^m) (u^n)) : m ≤ n := by
  by_contra! e
  have k := s.pass (s.mono_pow u (show n+1 ≤ m from e)) h
  rw [pow_succ'] at k
  exact s.strict (s.stable (z:=u^n) (by simpa using k))

lemma bottom (x : A) : (0:ℝ) ∈ below r u x :=
  ⟨0,1,by decide,by simpa using s.one x,by norm_num⟩

lemma upper {m n : ℕ} (hn : 0 < n) (h : r (x^n) (u^m)) :
    (m:ℝ)/n ∈ upperBounds (below r u x) := by
  rintro z ⟨i,j,hj,f,rfl⟩
  have a := s.power f n
  have b := s.power h j
  rw [← pow_mul,← pow_mul] at a b
  rw [mul_comm j n] at a
  have t := s.pow_bound (s.pass a b)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast t

lemma bounded (x : A) : BddAbove (below r u x) := by
  obtain ⟨l,h⟩ := s.cap x
  exact ⟨_,s.upper (n:=1) (by decide) (by simpa using h)⟩

lemma grade_lo {m n : ℕ} (hn : 0 < n) (h : r (u^m) (x^n)) :
    (m:ℝ) ≤ n * grade r u x := by
  rw [← div_le_iff₀' (show 0 < (n:ℝ) by positivity)]
  exact le_csSup (s.bounded x) ⟨m,n,hn,h,rfl⟩

lemma grade_hi {m n : ℕ} (hn : 0 < n) (h : r (x^n) (u^m)) :
    (n:ℝ) * grade r u x ≤ m := by
  rw [← le_div_iff₀' (show 0 < (n:ℝ) by positivity)]
  exact csSup_le ⟨0,s.bottom x⟩ (fun _ h' => s.upper hn h h')

lemma adjacent (x : A) (n : ℕ) :
    ∃ m : ℕ, r (u^m) (x^n) ∧ r (x^n) (u^(m+1)) := by
  let M := {m : ℕ | r (u^m) (x^n)}
  have hn : M.Nonempty := ⟨0,by simpa [M] using s.one (x^n)⟩
  obtain ⟨l,h⟩ := s.cap (x^n)
  have hb : BddAbove M := ⟨l,fun i e => s.pow_bound (s.pass e h)⟩
  refine ⟨sSup M,Nat.sSup_mem hn hb,?_⟩
  exact (s.linear _ _).resolve_right (fun e =>
    (Nat.not_succ_le_self (sSup M)) (le_csSup hb (show sSup M + 1 ∈ M from e)))

end Ordered


end
end Arbiter
