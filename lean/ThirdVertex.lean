import FourPointSlack

/- Choose a segment and a third vertex at which the distance has strictly smaller local slope than the segment speed. -/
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

lemma BadFour.bent (h : BadFour p a x b y) (line : Arc p a b v) :
    ∃ z t, Interior p a b z v t := by
  by_contra he
  obtain ⟨t,ht,ht',h₁,h₂⟩ := line.arm h.positive x (fun e => he ⟨x,e⟩)
  obtain ⟨s,hs,hs',h₃,h₄⟩ := line.arm h.positive y (fun e => he ⟨y,e⟩)
  have e := line.distance ht ht' hs hs'
  have g : p.gap x y ≤ p.gap (v t) x + p.gap (v t) (v s) + p.gap (v s) y := by
    linarith only [p.gap_triangle x (v t) y,p.gap_triangle (v t) (v s) y,
      p.gap_swap x (v t)]
  rcases le_total t s with w|w
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr w)] at e
    linarith only [e,g,h₂,h₃,lt_of_le_of_lt (le_max_right _ _) h]
  rw [abs_of_nonneg (sub_nonneg.mpr w)] at e
  linarith only [e,g,h₁,h₄,lt_of_le_of_lt (le_max_left _ _) h]

structure Bend where
  S : Type
  p : Tariff S
  a : S
  b : S
  z : S
  v : ℝ → S
  t : ℝ
  line : Arc p a b v
  long : 0 < p.gap a b
  inside : Interior p a b z v t

lemma NonTree.bend (h : NonTree) : Nonempty Bend := by
  obtain ⟨S,p,a,x,b,y,k⟩ := h
  let : Nonempty S := ⟨a⟩
  obtain ⟨q,e,w⟩ := p.segments (fun _ : Unit => a) (fun _ => b)
  have t := k.map e
  obtain ⟨z,r,g⟩ := t.bent (w ())
  exact ⟨⟨_,q,_,_,z,_,r,w (),t.positive,g⟩⟩

lemma Interior.map {f : S → R} {r : Tariff R} (h : Interior p a b z v t)
    (e : r.pull f = p) : Interior r (f a) (f b) (f z) (f ∘ v) t := by
  subst p
  simpa only [Interior,Tariff.pull_gap,Function.comp_apply] using h

lemma Interior.height (h : Interior p a b z v t) (l : Arc p a b v) : 0 < p.gap (v t) z := by
  have w := l.from_start h.1.le h.2.1.le
  by_contra! he
  have k := le_antisymm he (p.gap_pos _ _)
  have e := Tariff.gap_eq (p.gap_self a) k
  linarith only [k,w,e,h.2.2.1]

end
end Ledger
