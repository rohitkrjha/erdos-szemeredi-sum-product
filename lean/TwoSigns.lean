import OrderedAlternatives

/- Adjoin one inequality using a common numerator. Either ordering of two objects can be tested without assuming a group. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Arbiter
noncomputable section
open Classical
open Real (log exp)

variable {A : Type*} [CommMonoid A] {J : A → A → A} {r : A → A → Prop}
    {a b x y u v : A}

lemma sign_in (u v : A) (h : r a b) : Signed r u v a b :=
  ⟨0,by simpa using h⟩

lemma sign_reverse (r : A → A → Prop) (s : Rules J r) (u v : A) :
    Signed r u v v u := ⟨1,by simpa only [pow_one,mul_comm v u] using s.same (v*u)⟩

lemma sign_stable (h : Stable r) (u v : A) : Stable (Signed r u v) := by
  rintro x y z ⟨n,k⟩
  refine ⟨n,h (z:=z) ?_⟩
  rwa [mul_right_comm x,mul_right_comm y] at k

namespace Rules
variable (s : Rules J r)
include s

lemma later {m n : ℕ} (hu : r u v) (h : r (x*u^m) (y*v^m)) (hn : m ≤ n) :
    r (x*u^n) (y*v^n) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa only [pow_add,mul_assoc] using s.mul h (s.power hu l)

lemma sign (hu : r u v) : Rules J (Signed r u v) where
  same x := sign_in _ _ (s.same x)
  pass := by
    rintro x y z ⟨m,h⟩ ⟨n,k⟩
    refine ⟨m+n,?_⟩
    have a := s.put (u^n) h
    have b := s.put (v^m) k
    rw [mul_right_comm y] at b
    rw [mul_right_comm z] at b
    simpa only [mul_assoc,pow_add] using s.pass a b
  put := by
    rintro x y z ⟨n,h⟩
    refine ⟨n,?_⟩
    simpa only [mul_right_comm _ _ z] using s.put z h
  cases := by
    intro x y z w
    constructor
    · rintro ⟨n,h⟩
      rw [mul_assoc,s.cases,← mul_assoc x z,← mul_assoc y z] at h
      exact ⟨⟨n,h.1⟩,⟨n,h.2⟩⟩
    rintro ⟨⟨m,h⟩,⟨n,k⟩⟩
    refine ⟨max m n,?_⟩
    rw [mul_assoc,s.cases,← mul_assoc x z,← mul_assoc y z]
    exact ⟨s.later hu h (le_max_left ..),s.later hu k (le_max_right ..)⟩

lemma absorb (hc : Stable r) (u v : A) (m n : ℕ)
    (ha : r (a*u^m) (b*(J u v)^m)) (hb : r (a*v^n) (b*(J u v)^n)) : r a b := by
  induction m generalizing a b n with
  | zero => simpa using ha
  | succ m hi =>
    induction n generalizing a b with
    | zero => simpa using hb
    | succ n hj =>
      apply hc (z:=J u v)
      rw [mul_comm a, s.cases,mul_comm u a,mul_comm v a]
      constructor
      · apply hi (n:=n+1)
        · simpa only [pow_succ',mul_assoc] using ha
        · simpa only [mul_right_comm _ _ u,mul_right_comm _ _ (J u v)] using
            s.mul hb (s.first u v)
      · apply hj
        · simpa only [mul_right_comm _ _ v,mul_right_comm _ _ (J u v)] using
            s.mul ha (s.second u v)
        · simpa only [pow_succ',mul_assoc] using hb

lemma choice (hc : Stable r) (h : ¬r a b) (u v : A) :
    ¬ Signed r u (J u v) a b ∨ ¬ Signed r v (J u v) a b := by
  by_contra! hn
  obtain ⟨⟨m,p⟩,⟨n,q⟩⟩ := hn
  exact h (s.absorb hc u v m n p q)

end Rules


end
end Arbiter
