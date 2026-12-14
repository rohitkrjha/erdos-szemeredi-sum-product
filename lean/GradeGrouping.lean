import PositiveCounts
import UnitBatches

/- Chapter 7. Include unused grade as a counter. Subtract a minimal balanced vector, so both the used and remaining words have nonnegative grade. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

open Filter Menu Dyad
open scoped Pointwise
variable {S : Type} {A B C : Menu S} {D E : Finset (ℕ × Tile S)}
    {m n p k : ℕ} {x y : Tile S} {ε : ℝ}
variable {H K : Graded S} {i j : ℤ} {u : Tariff S → ℝ}

lemma finite_balanced {T : Type*} [PartialOrder T] [WellQuasiOrderedLE T]
    (P : T → Prop) : ∃ b : Finset T, (∀ v ∈ b, P v) ∧ ∀ v, P v → ∃ w ∈ b, w ≤ v := by
  let s := {v | Minimal P v}
  have f : s.Finite := by
    by_contra hf
    let a := Set.Infinite.natEmbedding s hf
    obtain ⟨m,n,hmn,h⟩ := WellQuasiOrderedLE.wqo (fun k => (a k).val)
    have k : (a n).val ≤ (a m).val := (a n).property.2 (a m).property.1 h
    exact hmn.ne (a.injective (Subtype.ext (le_antisymm h k)))
  refine ⟨f.toFinset,fun v hv => (f.mem_toFinset.mp hv).1,fun v hv => ?_⟩
  obtain ⟨w,hw,e⟩ := (Set.isPWO_of_wellQuasiOrderedLE {x | P x}).exists_le_minimal
    (show v ∈ {x | P x} from hv)
  exact ⟨w,f.mem_toFinset.mpr e,hw⟩

open Counts

theorem Rated.group (h : Rated H C u) (hu : ∀ q, 0 ≤ u q) :
    ∃ D, Affordable D C ∧ ∀ {n j x}, GWord H n j x → 0 ≤ j → Word D n x := by
  obtain ⟨b,hb,hmin⟩ := finite_balanced (kept (H:=H))
  let f (v : (↥H → ℕ) × ℕ) := (len v.1, out v.1)
  let D := b.image f
  refine ⟨D,?_,?_⟩
  · intro t ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    refine ⟨(hb v hv).1, fun q => (price h v.1 q).trans (sub_le_self _ ?_)⟩
    rw [(hb v hv).2]
    exact mul_nonneg (hu q) (by positivity)
  have aux (k : ℕ) (v : ↥H → ℕ) (hl : len v = k) (hg : 0 ≤ grade v) :
      Word D k (out v) := by
    induction k using Nat.strong_induction_on generalizing v with
    | h k ih =>
      rcases Nat.eq_zero_or_pos k with rfl|hp
      · rw [empty h hl]; exact .nil
      obtain ⟨⟨w,i⟩,hw,hle⟩ := hmin (v,(grade v).toNat) ⟨hl.symm ▸ hp,(Int.toNat_of_nonneg hg).symm⟩
      obtain ⟨t,ht⟩ := exists_add_of_le (show w ≤ v from hle.1)
      have hwg : grade w = i := (hb _ hw).2
      have hwl : 0 < len w := (hb _ hw).1
      have hi : i ≤ (grade v).toNat := hle.2
      rw [ht,len_add] at hl
      rw [ht,grade_add] at hg hi
      have a : Word D (len w) (out w) := Word.atom (f (w,i)) (Finset.mem_image_of_mem _ hw)
      have l := ih (len t) (by omega) t rfl (by omega)
      rw [ht,out_add,← hl]
      exact a.join l
  intro n j x hx hj
  obtain ⟨v,rfl,rfl,rfl⟩ := vector hx
  exact aux _ v rfl hj

end Ledger

end

