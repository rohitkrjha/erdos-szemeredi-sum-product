import ConvexDistance

/- A strict four-point violation forces a point on a segment where both endpoint triangle inequalities have slack. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
variable {S R T : Type} {ι : Type*} {F : Filter ι} {q : ι → Tariff S} {p : Tariff S}

open Sum
variable {I : Type}

variable {a b x y : S} {v w : ℝ → S} {ε t s : ℝ}

variable {z : S} {k L : ℝ}

def BadFour (p : Tariff S) (a x b y : S) :=
  max (p.gap a x + p.gap b y) (p.gap a y + p.gap b x) < p.gap a b + p.gap x y

def NonTree := ∃ (S : Type) (p : Tariff S) (a x b y : S), BadFour p a x b y

lemma BadFour.positive (h : BadFour p a x b y) : 0 < p.gap a b := by
  have h₁ := lt_of_le_of_lt (le_max_left _ _) h
  linarith only [h₁,p.gap_swap a x,p.gap_triangle x a y,p.gap_triangle a b y]

lemma BadFour.map {q : Tariff R} {f : S → R} (h : BadFour p a x b y) (e : q.pull f = p) :
    BadFour q (f a) (f x) (f b) (f y) := by
  subst p
  simpa only [BadFour,Tariff.pull_gap] using h

def Interior (p : Tariff S) (a b z : S) (v : ℝ → S) (t : ℝ) :=
  0 < t ∧ t < 1 ∧ p.gap a z < t*p.gap a b + p.gap (v t) z ∧
    p.gap b z < (1-t)*p.gap a b + p.gap (v t) z

lemma Track.arm (h : Arc p a b v) (l : 0 < p.gap a b) (z : S)
    (g : ¬ ∃ t, Interior p a b z v t) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p.gap a z = t*p.gap a b+p.gap (v t) z ∧
      p.gap b z = (1-t)*p.gap a b+p.gap (v t) z := by
  let t := ((p.gap a z-p.gap b z+p.gap a b)/2)/p.gap a b
  have e : t*p.gap a b = (p.gap a z-p.gap b z+p.gap a b)/2 := div_mul_cancel₀ _ l.ne'
  have hl : 0 ≤ t := nonneg_of_mul_nonneg_left
    (by linarith only [e,p.gap_triangle b a z,p.gap_swap a b]) l
  have hu : t ≤ 1 := le_of_mul_le_mul_right (by linarith only [e,p.gap_triangle a b z]) l
  have m := p.gap_triangle a (v t) z
  rw [h.from_start hl hu] at m
  refine ⟨t,hl,hu,?_⟩
  rcases m.eq_or_lt with hm|hm
  · exact ⟨hm,by linarith only [hm,e]⟩
  have k : p.gap b z < (1-t)*p.gap a b+p.gap (v t) z := by linarith only [e,hm]
  refine (g ⟨t,hl.lt_of_ne ?_,hu.lt_of_ne ?_,hm,k⟩).elim
  · intro ht
    rw [← ht,zero_mul,zero_add] at hm
    exact hm.ne (Tariff.gap_eq h.at_zero (p.gap_self z))
  intro ht
  rw [ht,sub_self,zero_mul,zero_add] at k
  exact k.ne (Tariff.gap_eq h.at_one (p.gap_self z))

end
end Ledger
