import RoundingOutputs

/- Attach an integral remainder and expand the output letters before a single rounding. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Approx
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

open Dyad
variable {X Y : Type} [Finite X] [Finite Y] {P : Board S X} {Q : Board S Y}
    {f : X → ℤ} {g : Y → ℤ} {a b c d : ℕ} {r s : ℝ}

lemma attach {k l : ℕ} (q : Approx D n P f (a+1+c) b r)
    (hg : ∀ j, |(g j:ℝ)| ≤ box c) (hs : 0 ≤ s) (hr : r*s ≤ box k)
    (t : ∀ y : X → ℤ, Outputs D n P y → Combo E m (P.prod Q) (tmul y g) s)
    (hl : ∀ y, Outputs E m (P.prod Q) y → ∀ j, |(y j:ℝ)| ≤ box l) :
    Approx E m (P.prod Q) (tmul f g) a (a+1+k+l+b+1) (r*s) := by
  obtain ⟨I,F,u,x,hi,hu,hx,hw⟩ := q
  have w := fun i => t (x i) (hx i)
  unfold Combo at w
  choose J G v y hj hv hy hz using w
  let : ∀ i, Fintype (J i) := G
  refine from_real (I:=Σ i, J i) (u:=fun p => u p.1 * v p.1 p.2)
    (v:=fun p => y p.1 p.2) ?_ hr (fun p => ?_) (fun p => hy p.1 p.2)
      (fun p => hl _ (hy p.1 p.2)) (fun j => ?_)
  · rw [Fintype.card_sigma,Nat.cast_sum]
    calc
      _ ≤ ∑ _ : I, s := Finset.sum_le_sum (fun i _ => hj i)
      _ = (Fintype.card I:ℝ)*s := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hi hs
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hv _ _)).trans (hu _).1
  have h : Short c (g j.2:ℝ) := ⟨hg _,2^c*g j.2,by simp [box]⟩
  have he := (hw j.1).scale h
  rw [Fintype.sum_sigma]
  simp only [mul_assoc,← Finset.mul_sum,← hz]
  simp only [tmul_apply,Int.cast_mul]
  rw [mul_comm (f j.1:ℝ)]
  convert he using 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end
end Ledger.Approx
