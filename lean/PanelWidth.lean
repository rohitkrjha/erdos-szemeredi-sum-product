import SumOfPositions
import FiniteLatticeTests

/- A one-dimensional bound for the charge of a finite panel. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E}
    {D : Finset E} {x y : E} {a b ε δ R : ℝ}

lemma Least.line_width (h : Least p) (u z : E) (L : Finset ℝ) (ne : L.Nonempty)
    (r : ∀ t ∈ L, a ≤ t ∧ t ≤ b) :
    p.width (L.image fun t => t • u + z) ≤ (b-a)*‖u‖ := by
  induction L using Finset.induction_on_max generalizing b with
  | empty => simp at ne
  | insert t L hu ih =>
    have ht := r t (Finset.mem_insert_self ..)
    rw [Finset.image_insert]
    rcases L.eq_empty_or_nonempty with g|g
    · rw [g,Finset.image_empty]
      change p.width {t • u + z} ≤ _
      rw [p.width_one]
      exact mul_nonneg (sub_nonneg.mpr (ht.1.trans ht.2)) (norm_nonneg _)
    let c := L.max' g
    have l : c ∈ L := L.max'_mem g
    have e := ih (b:=c) g (fun v hv =>
      ⟨(r v (Finset.mem_insert_of_mem hv)).1,L.le_max' _ hv⟩)
    apply (p.attach (Finset.mem_image_of_mem _ l) _).trans
    rw [h.metric,dist_add_right,dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hu _ l).le)]
    linarith only [e,mul_le_mul_of_nonneg_right ht.2 (norm_nonneg u)]

lemma Least.rectangle_width (h : Least p) (u v z : E) (ne : D.Nonempty)
    (r : ∀ x ∈ D, ∃ s t : ℝ, |s| ≤ a ∧ |t| ≤ b ∧ s • u + t • v = x-z) :
    p.width D ≤ (2*a)*‖u‖ + (2*b)*‖v‖ := by
  choose s t l m e using fun x : ↥D => r _ x.property
  let _ := ne.to_subtype
  let U := Finset.univ.image s
  let V := Finset.univ.image t
  have f : U.Nonempty := Finset.univ_nonempty.image _
  have g : V.Nonempty := Finset.univ_nonempty.image _
  have w := h.line_width u z U (a:=-a) (b:=a) f (by
    intro i hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    exact abs_le.mp (l x))
  have y := h.line_width v 0 V (a:=-b) (b:=b) g (by
    intro i hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    exact abs_le.mp (m x))
  rw [show a - -a = 2*a by ring] at w
  rw [show b - -b = 2*b by ring] at y
  refine le_trans (h.sum_width ne ?_) (add_le_add w y)
  intro x hx
  let i : ↥D := ⟨x,hx⟩
  refine ⟨_,Finset.mem_image_of_mem _ (Finset.mem_image_of_mem s (Finset.mem_univ i)),
    _,Finset.mem_image_of_mem _ (Finset.mem_image_of_mem t (Finset.mem_univ i)),?_⟩
  have k : s i • u + t i • v = x-z := e i
  rw [add_zero,add_right_comm,k,sub_add_cancel]


end
end Ledger
