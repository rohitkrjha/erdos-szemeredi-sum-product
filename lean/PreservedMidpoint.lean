import MidpointRescaling

/- Insert a midpoint without altering the value of any old menu. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Tariff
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

def Mid (p : Tariff S) (a b z : S) :=
  p.gap a z = p.gap a b / 2 ∧ p.gap z b = p.gap a b / 2

lemma Mid.of_le {z : S} (l : p.gap a z ≤ p.gap a b / 2)
    (r : p.gap z b ≤ p.gap a b / 2) : p.Mid a b z := by
  constructor <;> linarith only [l,r,p.gap_triangle a z b]

lemma Mid.map {q : Tariff R} {z : S} (e : q.pull f = p) (h : p.Mid a b z) :
    q.Mid (f a) (f b) (f z) := by
  subst p
  simpa only [Mid,pull_gap] using h

theorem midpoint [Finite S] (p : Tariff S) (a b : S) :
    ∃ q : Tariff (Option S), q.pull some = p ∧ q.Mid (some a) (some b) none := by
  by_cases h : ∀ A, p A = 0
  · obtain ⟨q,hq,hg⟩ := p.all_zero a h
    have t : q.pull some = p := ext hq
    have w := hg a b
    rw [← t,pull_gap] at w
    exact ⟨q,t,w⟩
  simp only [not_forall] at h
  obtain ⟨B,hB⟩ := h
  have hp := lt_of_le_of_ne (p.positive B) (Ne.symm hB)
  obtain ⟨q,hq,t⟩ := Request.obtain_price a b p B hp
  obtain ⟨r,hr,k⟩ := t.normalize hp (t.positive hq hp)
  refine ⟨r,hr,Mid.of_le ?_ ?_⟩
  · have w := k (Covers.left a b)
    rw [r.power,viaA,r.bit_cost,p.bit_cost,← hr,pull_gap,Nat.cast_ofNat,← mul_assoc] at w
    linarith only [le_of_mul_le_mul_right w (Real.log_pos (by norm_num))]
  have w := k (Covers.right a b)
  rw [r.power,viaB,r.bit_cost,p.bit_cost,← hr,pull_gap,Nat.cast_ofNat,← mul_assoc] at w
  linarith only [le_of_mul_le_mul_right w (Real.log_pos (by norm_num))]

end
end Ledger.Tariff
