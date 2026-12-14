import StrictRequests
import RatioTests

/- Existence of a price passing every strict request follows from finite separation and descent. -/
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

def Observes (a b : S) (p : Tariff S) (q : Tariff (Option S)) :=
  ∀ {X A B}, Covers a b X A → p A < p B → q X ≤ q (send some B)

lemma Request.obtain_price [Finite S] (a b : S) (p : Tariff S) (t : Menu S) (ht : 0 < p t) :
    ∃ q : Tariff (Option S), q (base _) = 1 ∧ Observes a b p q := by
  let Bad (u : Request a b p) : Set (Menu (Option S) → ℝ) :=
    {q | q (send some u.budget) < q u.offer}
  have op (u : Request a b p) : IsOpen (Bad u) :=
    isOpen_lt (continuous_apply _) (continuous_apply _)
  let K := Arbiter.spectrum alt Compare (base (Option S))
  have h : ¬ K ⊆ ⋃ u, Bad u := by
    intro h
    obtain ⟨D,hD⟩ := (Arbiter.compact_spectrum alt (units (S:=Option S))).elim_finite_subcover
      Bad op h
    obtain ⟨v,hv⟩ := Request.collect a b p t ht D
    refine (not_le_of_gt v.strict) (p.order (v.fits.descend ?_))
    apply compare_of_prices
    intro q hq
    obtain ⟨u,hu,k⟩ := Set.mem_iUnion₂.mp (hD hq)
    by_contra! l
    exact (not_le_of_gt k) (hv q hq l.le _ hu)
  obtain ⟨q,hq,hg⟩ := Set.not_subset.mp h
  change Price q at hq
  refine ⟨Tariff.fromPrice hq,hq.unit,?_⟩
  intro X A B k l
  exact le_of_not_gt (fun m => hg (Set.mem_iUnion.mpr ⟨⟨X,A,B,k,l⟩,m⟩))

namespace Observes

variable {q : Tariff (Option S)} (h : Observes a b p q)
include h
lemma bound (k : Covers a b X A) (l : 0 < p B) :
    q X * p B ≤ p A * q (send some B) := by
  apply ratio_order (p.positive _) l (q.positive _)
  intro m n hm
  have k' := h (k.power m) (B:=B^n) (by rw [p.power,p.power];exact hm)
  rwa [q.power,map_pow,q.power] at k'

lemma exact_cost (A : Menu S) (l : 0 < p B) :
    q (send some A) * p B = p A * q (send some B) := by
  refine le_antisymm (h.bound (Covers.old _ _ _) l) ?_
  rcases (p.positive A).eq_or_lt with t|t
  · rw [← t,zero_mul]
    exact mul_nonneg (q.positive _) l.le
  rw [mul_comm (p A),mul_comm (q (send some A))]
  exact h.bound (Covers.old a b B) t

end Observes

end
end Ledger
