import UniformSmoothing

/- Translation of a smaller box into the original domain, including the two smoothing offsets. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C : ℝ}
variable {f : Grid → ℝ} {x v : Grid}
variable {S I : Type} {p : Tariff S} {g : Grid → S}
    {q : Tariff (Toss m (r*m) → S)}
    (h : Bary p (Toss m (r*m)) q) (hr : 0 < r) (hm : 0 < m)

lemma inject_atGrid : Function.Injective (atGrid (r:=n)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simpa [atGrid,Fin.ext_iff] using h

def place (n : ℕ) (t : Toss m r) (x : Box n) : Box ((n+r)+r) :=
  (⟨x.1.val+t.2.1.1.val+t.2.2.1.val,by omega⟩,⟨x.2.val+t.2.1.2.val+t.2.2.2.val,by omega⟩)

lemma place_grid (t : Toss m r) (x : Box n) : atGrid (place n t x) = atGrid x + noise t := by
  ext <;> simp [atGrid,place,noise,add_assoc]

lemma translate_sum (t : Toss m r) (n : ℕ) (f : Grid → ℝ) (e : ∀ x, 0 ≤ f x) :
    (∑ i : Box n, f (atGrid i + noise t)) ≤ ∑ i : Box (n+r+r), f (atGrid i) := by
  have k : Function.Injective (place n t) := by
    intro i j h
    apply inject_atGrid
    exact add_right_cancel (show atGrid i + noise t = atGrid j + noise t by
      rw [← place_grid,← place_grid,h])
  rw [show (∑ i : Box n, f (atGrid i + noise t)) =
      ∑ i ∈ Finset.univ.image (place n t), f (atGrid i) by
    rw [Finset.sum_image k.injOn]
    simp only [place_grid]]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => e _)

include h hm hr in
theorem average [Nonempty I] (n : ℕ) (v : I → Grid) (A : Pack I) (f : Grid → S) :
    (∑ i : Box n, (q.pull (fun a => blurred m r f (atGrid i+v a))).cost A) ≤
      ∑ i : Box (n+r*m+r*m), (p.pull (fun a => f (atGrid i+v a))).cost A := by
  let w := fun x => (p.pull (fun a => f (x+v a))).cost A
  have e (i : Box n) :
      (Fintype.card (Toss m (r*m)):ℝ) * (q.pull (fun a => blurred m r f (atGrid i+v a))).cost A ≤
      ∑ j : Toss m (r*m), w (atGrid i + noise j) := by
    have d := h.jensen (fun a => blurred m r f (atGrid i+v a)) (Menu.just (Tile.make A))
    refine d.trans_eq ?_
    apply Finset.sum_congr rfl
    intro j _
    simp only [blurred,add_right_comm (atGrid i) (v _),w,Tariff.cost,Tariff.tile]
  apply (mul_le_mul_iff_right₀ (by rw [card]; positivity :
    0 < (Fintype.card (Toss m (r*m)):ℝ))).mp
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (fun i _ => e i)).trans
  rw [Finset.sum_comm]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
      translate_sum (j : Toss m (r*m)) n w (fun x => Tariff.cost_pos _ _)


end
end Ledger.Smooth
