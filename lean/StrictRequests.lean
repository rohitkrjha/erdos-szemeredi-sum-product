import CutAtMidpoint

/- Combine finitely many constraints into a single comparison by taking products of their right sides. -/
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

structure Request (a b : S) (p : Tariff S) where
  offer : Menu (Option S)
  cost : Menu S
  budget : Menu S
  fits : Covers a b offer cost
  strict : p cost < p budget

namespace Request
variable (u v : Request a b p)

def passes (q : Menu (Option S) → ℝ) := q u.offer ≤ q (send some u.budget)

def combine : Request a b p where
  offer := alt (u.offer * send some v.budget) (send some u.budget * v.offer)
  cost := alt (u.cost * v.budget) (u.budget * v.cost)
  budget := u.budget * v.budget
  fits := (u.fits.mul (Covers.old a b v.budget)).alt ((Covers.old a b u.budget).mul v.fits)
  strict := by
    simp only [p.either,p.times,max_lt_iff]
    exact ⟨add_lt_add_left u.strict _,add_lt_add_right v.strict _⟩

lemma split [Finite S] {q : Menu (Option S) → ℝ} (h : Price q)
    (k : (u.combine v).passes q) : u.passes q ∧ v.passes q := by
  simp only [passes,combine,map_mul,h.either,h.times,max_le_iff] at k ⊢
  exact ⟨le_of_add_le_add_right k.1,le_of_add_le_add_left k.2⟩

variable (a b p) [Finite S]

lemma collect (t : Menu S) (ht : 0 < p t) (D : Finset (Request a b p)) :
    ∃ v : Request a b p, ∀ q, Price q → v.passes q → ∀ u ∈ D, u.passes q := by
  induction D using Finset.induction_on with
  | empty =>
    exact ⟨⟨_,_,t,Covers.old a b 1,by rw [p.neutral];exact ht⟩,by simp⟩
  | @insert u D _ ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨u.combine v,fun q hq k r hr => ?_⟩
    obtain ⟨l,h⟩ := split u v hq k
    rcases Finset.mem_insert.mp hr with rfl|w
    · exact l
    exact hv q hq h _ w

end Request

end
end Ledger
