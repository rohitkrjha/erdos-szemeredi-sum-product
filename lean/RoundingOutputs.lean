import BoundedAlphabet

/- Replace real scalars by short dyadics after the finite output list has been chosen. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

open Dyad
variable {X Y : Type} [Finite X] [Finite Y] {P : Board S X} {Q : Board S Y}
    {f : X → ℤ} {g : Y → ℤ} {a b c d : ℕ} {r s : ℝ}

lemma Approx.from_real {I : Type} [Fintype I] {u : I → ℝ} {v : I → X → ℤ}
    {k l : ℕ} (hi : (Fintype.card I : ℝ) ≤ r) (hr : r ≤ box k)
    (hu : ∀ i, |u i| ≤ box b) (hv : ∀ i, Outputs D n P (v i))
    (hw : ∀ i j, |(v i j : ℝ)| ≤ box l)
    (he : ∀ j, Close (a+1) (f j) (∑ i, u i * (v i j:ℝ))) :
    Approx D n P f a (a+1+k+l+b+1) r := by
  choose t ht hd using fun i => Dyad.round _ (a+1+k+l) (hu i)
  refine ⟨I,inferInstance,t,v,hi,ht,hv,fun j =>
    merge le_rfl (he j) (sum_bound (hi.trans hr) ?_)⟩
  intro i
  refine ⟨0,?_⟩
  rw [Int.cast_zero,mul_zero,sub_zero,← sub_mul,abs_mul]
  apply (mul_le_mul (hd i) (hw i j) (abs_nonneg _) (inv_pos.mpr (pos _)).le).trans
  rw [add (a+1+k) l,mul_inv_rev,mul_right_comm,inv_mul_cancel₀ (pos l).ne',one_mul]

lemma Combo.approx {k l : ℕ} (h : Combo D n P f r) (a : ℕ) (hr : r ≤ box k)
    (hl : ∀ y : X → ℤ, Outputs D n P y → ∀ j, |(y j:ℝ)| ≤ box l) :
    Approx D n P f a (a+1+k+l+1) r := by
  obtain ⟨I,F,u,v,hi,hu,hv,he⟩ := h
  exact Approx.from_real (u:=u) (b:=0) hi hr (fun i => by simpa using hu i)
    hv (fun i => hl _ (hv i)) (fun j => zero_of_equal _ (he j))

end
end Ledger
