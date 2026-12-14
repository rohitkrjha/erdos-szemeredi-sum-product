import BookFromTariff
import AdditionalEndpoint

/- The wire metric and elementary bounds for every coordinate of a price. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Tariff
noncomputable section
open Classical
open Real (log exp)

open Menu
open scoped Pointwise
variable {S R T X Y I J : Type} {A B : Menu S} {x y : Tile S}
    {U V : Pack S} {a b c : ℝ}

variable {s t z : S}

variable (p : Tariff S)

@[simp] lemma width_one (s : S) : p.width {s} = 0 := by
  let u : ↥({s} : Finset S) → S := Subtype.val
  let W := Pack.diag u (Fin 2)
  have h : W.B.supp ⊆ {s} := (Board.supp_shared u _).trans (by
    rintro _ ⟨x,rfl⟩
    exact Finset.mem_singleton.mp x.property)
  change p.cost W / log 2 = _
  rw [p.one_site h,zero_div]

@[simp] lemma gap_self (s : S) : p.gap s s = 0 := by simp [gap]

lemma gap_triangle (s t z : S) : p.gap s z ≤ p.gap s t + p.gap t z := by
  have h := p.attach (D:={t,z}) (s:=t) (by simp) s
  have k := p.width_mono (D:={s,z}) (L:={s,t,z}) (by simp) (by grind)
  exact k.trans (h.trans_eq (add_comm ..))

lemma width_star (s : S) (D : Finset S) :
    p.width (insert s D) ≤ ∑ t ∈ D, p.gap t s := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert t D ht ih =>
    rw [Finset.sum_insert ht,Finset.insert_comm]
    exact (p.attach (Finset.mem_insert_self s D) t).trans
      ((add_le_add_left ih _).trans_eq (add_comm ..))

lemma bound (U : Pack S) {D : Finset S} (hd : D.Nonempty) (hs : U.B.supp ⊆ D) :
    p.cost U ≤ p.width D * log (Nat.card U.X) := by
  let := hd.to_subtype
  have e : Set.range (Subtype.val : ↥D → S) = ↑D := Subtype.range_val
  exact (p.tile_mono (Tile.below_diag (u:=(Subtype.val : ↥D → S)) U (hs.trans e.ge))).trans_eq
    (p.diag_width e U.X)

lemma star (U : Pack S) (s : S) {D : Finset S} (hs : U.B.supp ⊆ D) :
    p.cost U ≤ (∑ t ∈ D, p.gap t s) * log (Nat.card U.X) :=
  (p.bound U (Finset.insert_nonempty s D) (hs.trans (Finset.coe_subset.mpr
    (Finset.subset_insert ..)))).trans (mul_le_mul_of_nonneg_right (p.width_star s D)
      (Real.log_nonneg (by exact_mod_cast (Nat.card_pos (α:=U.X)))))

lemma edge_width (s t : S) : p.tile (Tile.edge s t (Fin 2)) = p.gap s t*log 2 := by
  simpa using p.edge_cost s t (Fin 2)

lemma edge_book (s t : S) (X : Type) [Finite X] [Nonempty X] :
    p.book.cost s t X = p.gap s t*log (Nat.card X) :=
  (p.book_real (Pack.line s t X)).trans (p.edge_cost s t X)

end
end Ledger.Tariff
