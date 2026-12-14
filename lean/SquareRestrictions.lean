import SquareFactors
import RationalNetworks

/- Every rational restriction of a square admits a certificate with finite height. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Square
noncomputable section
open Classical
open Real (log exp)

open Dyad Menu Filter
open scoped Pointwise
variable {X Y Z K : Type} {w u v m n i j c b : ℕ}
variable {P : Board Site X} {Q : Board Site Y} {f : X → ℤ} {g : Y → ℤ} {s : Site}
    {A : Table X ℤ u v} {A' : Table Y ℤ i j} {U V : Pack Site}

lemma from_supply [Finite X] (h : (supply u v).B.Res (supply u v).rat P (Int.cast ∘ f : X → ℚ)) :
    ∃ c, Has P f (u+v) c := by
  let Q : Board Site (Wires u v) := (supply u v).B
  let T : Wires u v → ℚ := (supply u v).rat
  change Q.Res T P _ at h
  rw [Board.res_iff] at h
  obtain ⟨F,hF,e⟩ := h
  obtain ⟨A,B,C,D,hA,hB,hC,hD,k⟩ := factors hF
  let i₀ : Label u := 0
  let a₀ : Label v := 0
  let L : Table X ℚ u v := fun x i b => A (setFour i i₀ a₀ b,x)
  let M : Table X ℚ u v := fun x i a => B (setFour i i₀ a a₀,x)
  let N : Table X ℚ u v := fun x j a => C (setFour i₀ j a a₀,x)
  let R : Table X ℚ u v := fun x j b => D (setFour i₀ j a₀ b,x)
  have l : Local P 0 L := fun _ _ _ _ h => hA _ _ ⟨Q.refl _ _,h⟩
  have m : Local P 1 M := fun _ _ _ _ h => hB _ _ ⟨Q.refl _ _,h⟩
  have n : Local P 2 N := fun _ _ _ _ h => hC _ _ ⟨Q.refl _ _,h⟩
  have r : Local P 3 R := fun _ _ _ _ h => hD _ _ ⟨Q.refl _ _,h⟩
  apply rational l m n r
  intro x
  have t : (f x:ℚ) = ∑ i, ∑ j, ∑ a, ∑ b, F (setFour i j a b,x) :=
    (e x).trans (collapse (fun t : Wires u v => F (t,x)))
  rw [t,value]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [k]
  have a1 : A (setFour i j a b,x) = L x i b := by
    apply hA
    exact ⟨by simp [Q,supply,pair,Pack.pair,Pack.line,Board.wire,setFour,Site],P.refl ..⟩
  have a2 : B (setFour i j a b,x) = M x i a := by
    apply hB
    exact ⟨by simp [Q,supply,pair,Pack.pair,Pack.line,Board.wire,setFour,Site],P.refl ..⟩
  have a3 : C (setFour i j a b,x) = N x j a := by
    apply hC
    exact ⟨by simp [Q,supply,pair,Pack.pair,Pack.line,Board.wire,setFour,Site],P.refl ..⟩
  have a4 : D (setFour i j a b,x) = R x j b := by
    apply hD
    exact ⟨by simp [Q,supply,pair,Pack.pair,Pack.line,Board.wire,setFour,Site],P.refl ..⟩
  rw [a1,a2,a3,a4]


end
end Ledger.Square
