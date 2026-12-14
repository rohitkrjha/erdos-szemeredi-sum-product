import FixedLayout

/- A panel carries one shared bit even when it has many sites. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
open scoped Pointwise
variable {S I J : Type} {p q : Tariff S} {D : Finset S} {b : ℝ}

def flag (D : Finset S) := Tile.diag (Subtype.val : ↥D → S) (Fin 2)

lemma Tariff.flag_fee (p : Tariff S) (D : Finset S) :
    p.tile (flag D) = p.width D * log 2 := by
  rw [Tariff.width,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  rfl

lemma Tariff.tile_prod (p : Tariff S) (K : Finset I) (f : I → Tile S) :
    p.tile (∏ i ∈ K, f i) = ∑ i ∈ K, p.tile (f i) := by
  induction K using Finset.induction_on with
  | empty => simp
  | insert i U h k => rw [Finset.prod_insert h,Finset.sum_insert h,p.tile_mul,k]

lemma Tariff.menu_prod (p : Tariff S) (K : Finset I) (f : I → Menu S) :
    p (∏ i ∈ K, f i) = ∑ i ∈ K, p (f i) := by
  induction K using Finset.induction_on with
  | empty => simp
  | insert i U h k => rw [Finset.prod_insert h,Finset.sum_insert h,p.times,k]

lemma Tariff.in_flag {x y : S} (p : Tariff S) (hx : x ∈ D) (hy : y ∈ D) :
    p.gap x y ≤ p.width D :=
  p.width_mono (Finset.insert_nonempty ..) (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))


end
end Ledger
