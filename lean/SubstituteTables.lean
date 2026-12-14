import TableApproximation
import WeightedErrors

/- Substituting a finer approximation into each integral summand. Block maps have already acted on the entries. -/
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

lemma sub {k : ℕ} (q : Approx D n P f (a+1) b r) (hr : r ≤ box k) (hs : 0 ≤ s)
    (t : ∀ y : X → ℤ, Outputs D n P y → Approx E n P y (a+1+k+b) c s) :
    Approx E n P f a (b+c) (r*s) := by
  obtain ⟨I,F,u,x,hi,hu,hx,hw⟩ := q
  have g := fun i => t (x i) (hx i)
  unfold Approx at g
  choose J G v y hj hv hy hz using g
  let : ∀ i, Fintype (J i) := G
  refine ⟨Σ i, J i, inferInstance, fun w => u w.1 * v w.1 w.2,
    fun w => y w.1 w.2,?_,fun w => (hu w.1).prod (hv w.1 w.2),
    fun w => hy w.1 w.2,fun j => ?_⟩
  · rw [Fintype.card_sigma,Nat.cast_sum]
    calc
      _ ≤ ∑ _ : I, s := Finset.sum_le_sum (fun i _ => hj i)
      _ = (Fintype.card I:ℝ)*s := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hi hs
  rw [Fintype.sum_sigma]
  apply Dyad.merge (le_refl _) (hw j)
  apply Dyad.sum_bound (k:=k) (hi.trans hr)
  intro i
  simp only [mul_assoc,← Finset.mul_sum]
  exact (hz i j).scale (hu i)

lemma natural {U : Pack S} (q : Approx D n U.B U.x a b r)
    (h : x = Tile.make U) :
    Approx D n x.read.B x.read.x a b r :=
  q.same ((Tile.make_read _).trans h)


end
end Ledger.Approx
