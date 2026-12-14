import ExpansionCost

/- Real combinations with coefficient bound one, before dyadic rounding. -/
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

def Combo (D : Finset (ℕ × Tile S)) (n : ℕ) (P : Board S X) (f : X → ℤ) (r : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (u : I → ℝ) (v : I → X → ℤ),
    (Fintype.card I:ℝ) ≤ r ∧ (∀ i, |u i| ≤ 1) ∧ (∀ i, Outputs D n P (v i)) ∧
    ∀ j, (f j:ℝ) = ∑ i, u i * (v i j:ℝ)

namespace Combo

lemma unit (h : Outputs D n P f) (hr : 1 ≤ r) : Combo D n P f r :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => f,by simpa using hr,
    fun _ => by simp,fun _ => h,by simp⟩

lemma zero (P : Board S X) (D : Finset (ℕ × Tile S)) (n : ℕ) (hr : 0 ≤ r) :
    Combo D n P 0 r :=
  ⟨Empty,inferInstance,fun _ => 0,fun _ => 0,by simpa using hr,by simp,by simp,by simp⟩

lemma weaken (h : Combo D n P f r) (hd : D ⊆ E) (hr : r ≤ s) :
    Combo E n P f s := by
  obtain ⟨I,F,u,v,hv,hu,q,e⟩ := h
  exact ⟨I,F,u,v,hv.trans hr,hu,fun i => (q i).mono hd,e⟩

lemma same {U V : Pack S} (h : Combo D n V.B V.x r)
    (e : Tile.make U = Tile.make V) : Combo D n U.B U.x r := by
  obtain ⟨p,k,l⟩ := Tile.make_eq.mp e
  obtain ⟨I,F,u,v,hv,hu,q,w⟩ := h
  exact ⟨I,F,u,fun i => v i ∘ p,hv,hu,fun i => (q i).back k (fun _ => rfl),
    fun j => by rw [l];exact w (p j)⟩

lemma join (h : Combo D n P f r) (k : Combo D m Q g s) :
    Combo D (n+m) (P.prod Q) (tmul f g) (r*s) := by
  obtain ⟨I,F,u,v,hv,hu,q,w⟩ := h
  obtain ⟨J,G,t,z,hz,ht,p,e⟩ := k
  refine ⟨I × J,inferInstance,fun i => u i.1*t i.2,fun i => tmul (v i.1) (z i.2),
    ?_,fun i => ?_,fun i => (q _).join (p _),fun j => ?_⟩
  · rw [Fintype.card_prod,Nat.cast_mul]
    exact mul_le_mul hv hz (by positivity) ((by positivity : (0:ℝ) ≤ Fintype.card I).trans hv)
  · rw [abs_mul]
    exact (mul_le_mul (hu _) (ht _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  simp only [tmul_apply,Int.cast_mul,w,e,Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Combo

end
end Ledger
