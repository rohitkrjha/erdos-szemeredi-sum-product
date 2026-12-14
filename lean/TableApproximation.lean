import DyadicError
import BlockOutput

/- Approximation of a whole table, with separate parameters for bit precision, allowed scalar size and number of alternatives. -/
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

def Approx (D : Finset (ℕ × Tile S)) (n : ℕ) (P : Board S X) (f : X → ℤ)
    (a b : ℕ) (r : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (u : I → ℝ) (x : I → X → ℤ),
    (Fintype.card I:ℝ) ≤ r ∧ (∀ i, Short b (u i)) ∧ (∀ i, Outputs D n P (x i)) ∧
    ∀ j, Close a (f j) (∑ i, u i * (x i j : ℝ))

namespace Approx

lemma unit (q : Outputs D n P f) (a b : ℕ) (h : 1 ≤ r) :
    Approx D n P f a b r := by
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => f,by simpa using h,
    fun _ => Short.one _,fun _ => q,fun j => ?_⟩
  simp [Close.refl]

lemma zero (D : Finset (ℕ × Tile S)) (n : ℕ) (P : Board S X) (a b : ℕ)
    (h : 1 ≤ r) : Approx D n P 0 a b r := unit (Outputs.zero D n P) a b h

lemma weaken (h : Approx D n P f a b r) (hd : D ⊆ E) (ha : c ≤ a)
    (hb : b ≤ d) (hr : r ≤ s) :
    Approx E n P f c d s := by
  obtain ⟨I,F,u,x,l,m,p,q⟩ := h
  exact ⟨I,F,u,x,l.trans hr,fun i => (m i).mono hb,fun i => (p i).mono hd,
    fun j => (q j).mono ha⟩

lemma back (h : Approx D n Q g a b r) {e : X ≃ Y}
    (he : ∀ t i j, P.rel t i j ↔ Q.rel t (e i) (e j))
    (hf : ∀ i, f i = g (e i)) :
    Approx D n P f a b r := by
  obtain ⟨I,F,u,x,l,m,p,q⟩ := h
  exact ⟨I,F,u,fun i => x i ∘ e,l,m,fun i => (p i).back he (fun _ => rfl),
    fun j => by rw [hf];exact q (e j)⟩

lemma same {U V : Pack S} (h : Approx D n V.B V.x a b r)
    (e : Tile.make U = Tile.make V) : Approx D n U.B U.x a b r := by
  obtain ⟨i,k,l⟩ := Tile.make_eq.mp e
  exact h.back k l

end Approx


end
end Ledger
