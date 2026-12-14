import UnitGrade

/- The upper and lower grades at level n differ by at most one. This already gives additivity. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Arbiter
noncomputable section
open Classical
open Real (log exp)

variable {A : Type*} [CommMonoid A] {J : A → A → A} {r : A → A → Prop}
    {a b x y u v : A}

structure RealRule (J : A → A → A) (r : A → A → Prop) (u : A) (p : A → ℝ) : Prop where
  unit : p u = 1
  positive (x : A) : 0 ≤ p x
  order {x y : A} : r x y → p x ≤ p y
  times (x y : A) : p (x*y) = p x + p y
  either (x y : A) : p (J x y) = max (p x) (p y)

lemma tiny {a b : ℝ} (h : ∀ n : ℕ, 0 < n → n*a ≤ n*b+2) : a ≤ b := by
  by_contra! g
  obtain ⟨n,e⟩ := exists_nat_gt (2/(a-b))
  have hn : 0 < (n:ℝ) := lt_trans (by exact div_pos (by norm_num) (sub_pos.mpr g)) e
  rw [div_lt_iff₀ (sub_pos.mpr g)] at e
  linarith only [e,h n (by exact_mod_cast hn)]

namespace Ordered
variable (s : Ordered J r u)
include s

lemma increasing (h : r x y) : grade r u x ≤ grade r u y := by
  refine csSup_le_csSup (s.bounded y) ⟨_,s.bottom x⟩ ?_
  rintro z ⟨m,n,hn,q,rfl⟩
  exact ⟨m,n,hn,s.pass q (s.power h n),rfl⟩

lemma bound (x y : A) (n : ℕ) (hn : 0 < n) :
    (n:ℝ)*grade r u (x*y) ≤ n*(grade r u x + grade r u y) + 2 ∧
    (n:ℝ)*(grade r u x + grade r u y) ≤ n*grade r u (x*y) + 2 := by
  obtain ⟨m,h,k⟩ := s.adjacent x n
  obtain ⟨l,q,t⟩ := s.adjacent y n
  have a := s.mul h q
  have b := s.mul k t
  rw [← pow_add,← mul_pow] at a b
  have ea := s.grade_lo hn a
  have eb := s.grade_hi hn b
  have ek := s.grade_hi hn k
  have et := s.grade_hi hn t
  push_cast at ea eb ek et
  constructor
  · linarith only [eb,s.grade_lo hn h,s.grade_lo hn q]
  · linarith only [ea,ek,et]

lemma additive (x y : A) : grade r u (x*y) = grade r u x + grade r u y :=
  le_antisymm (tiny fun n hn => (s.bound x y n hn).1)
    (tiny fun n hn => (s.bound x y n hn).2)

theorem price : RealRule J r u (grade r u) where
  unit := by
    have h := s.same (u^1)
    exact le_antisymm (by simpa using s.grade_hi (n:=1) (by decide) h)
      (by simpa using s.grade_lo (n:=1) (by decide) h)
  positive x := le_csSup (s.bounded x) (s.bottom x)
  order := s.increasing
  times := s.additive
  either x y := by
    refine le_antisymm ?_ (max_le (s.increasing (s.first x y))
      (s.increasing (s.second x y)))
    rcases s.linear x y with h|h
    · exact (s.increasing ((s.sup _ _ _).mpr ⟨h,s.same _⟩)).trans (le_max_right ..)
    exact (s.increasing ((s.sup _ _ _).mpr ⟨s.same _,h⟩)).trans (le_max_left ..)

end Ordered


end
end Arbiter
