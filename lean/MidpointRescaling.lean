import MidpointConstraints
import VanishingMetric

/- The new price is positive on the old system and can be normalized to extend it exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
open Menu
variable {S R T : Type} {f : S → R} {g : R → S} {n m : ℕ} {x y : Tile S}
    {u v : Tile R} {A B : Menu S} {C L : Menu R}
    {D : Finset (ℕ × Tile S)} {E : Finset (ℕ × Tile R)}

variable {a b : S} {X Y Z : Menu (Option S)}

variable {p : Tariff S}

namespace Tariff
@[ext] lemma ext {q : Tariff S} (h : ∀ A, p A = q A) : p = q := by
  have e : p.value = q.value := funext h
  cases p
  cases q
  simp_all

@[simp] lemma pull_twice (p : Tariff T) (u : S → R) (v : R → T) :
    (p.pull v).pull u = p.pull (v ∘ u) := by
  ext A
  simp only [pull_at,send_send]

@[simp] lemma pull_id (p : Tariff S) : p.pull id = p := by
  ext A
  simp

end Tariff

namespace Observes
variable {q : Tariff (Option S)} (h : Observes a b p q)
include h

lemma positive [Finite S] (hq : q (base _) = 1) (hp : 0 < p B) :
    0 < q (send some B) := by
  by_contra! ht
  have t := le_antisymm ht (q.positive _)
  have zero (A : Menu S) : q.pull some A = 0 := by
    have e := h.exact_cost A hp
    rw [t,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_right hp.ne'
  have k := h.bound (Covers.left a b) hp
  rw [q.power,viaA,q.bit_cost,t,mul_zero] at k
  have l := le_of_mul_le_mul_right (k.trans_eq (zero_mul (p B)).symm) hp
  have e := le_of_mul_le_mul_left (l.trans_eq (mul_zero (↑(2:ℕ):ℝ)).symm) (by norm_num)
  have g := le_of_mul_le_mul_right (e.trans_eq (zero_mul (log 2)).symm)
    (Real.log_pos (by norm_num))
  have d : ∀ x : Option S, q.gap x (some a) = 0 := by
    rintro (_|x)
    · rw [q.gap_swap]
      exact le_antisymm g (q.gap_pos ..)
    rw [← q.pull_gap some]
    exact (q.pull some).gap_of_zero zero _ _
  exact zero_ne_one ((q.zero_of_gap _ d _).symm.trans hq)

lemma normalize (hp : 0 < p B) (hq : 0 < q (send some B)) :
    ∃ r : Tariff (Option S), r.pull some = p ∧
      ∀ {X A}, Covers a b X A → r X ≤ p A := by
  let r := q.scale (p B / q (send some B)) (by positivity)
  refine ⟨r,Tariff.ext (fun A => ?_),fun {X A} k => ?_⟩
  · unfold r
    rw [Tariff.pull_at,Tariff.scale_at,div_mul_eq_mul_div,div_eq_iff hq.ne',mul_comm]
    exact h.exact_cost _ hp
  unfold r
  rw [Tariff.scale_at,div_mul_eq_mul_div,div_le_iff₀ hq,mul_comm]
  exact h.bound k hp
end Observes

end
end Ledger
