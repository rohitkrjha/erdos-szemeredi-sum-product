import LayerPowers

/- One unit of real size per shared bit, regardless of its number of sites. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {I : Type 1} {S R : Type} {U V : Pack S} {x y : Tile S}
    {w : I → Tariff S} {c e : I → ℝ} {μ : I → ℝ} {γ a b : ℝ} {n m k l : ℕ}

lemma Arch.bit {J : Type} [Finite J] [Nonempty J] :
    Arch (shared J (Fin 2) ℤ) 1 := by
  let _ := Fintype.ofFinite J
  have h (u : J → Fin 2) : ((shared J (Fin 2) ℤ u:ℤ):ℝ)^2 =
      shared J (Fin 2) ℝ u * 1 := by simp [shared,ite_pow]
  rw [Arch,weight_eq]
  simp_rw [h]
  rw [Board.shared_sum (fun _ => (1:ℝ))]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,mul_one]
  linarith only [Real.add_one_le_exp 2]

lemma Shred.flagged (D : Finset S) (hd : D.Nonempty) :
    Shred w μ γ (flag D) (fun i => (w i).tile (flag D)) 1 0 := by
  let _ : Nonempty ↥D := hd.to_subtype
  apply plain (U:=Pack.diag (Subtype.val : ↥D → S) (Fin 2)) (fun _ => le_rfl)
  exact Arch.bit

def Menu.Limited (B : Menu S) (a : ℝ) := ∀ x ∈ B.val, Arch (Tile.read x).x a

lemma Menu.limit_exists (B : Menu S) : ∃ a, 0 ≤ a ∧ B.Limited a := by
  refine ⟨∑ x ∈ B.val, weight (Tile.read x).x,Finset.sum_nonneg
    (fun _ _ => weight_nn _),fun x hx => ?_⟩
  have h := Finset.single_le_sum (f:=fun y => weight (Tile.read y).x)
    (fun _ _ => weight_nn _) hx
  apply Arch.mono (a:=weight (Tile.read x).x) _ h
  exact (by linarith [weight_nn (Tile.read x).x] :
    weight (Tile.read x).x ≤ 2*weight (Tile.read x).x + 1).trans (Real.add_one_le_exp _)

end
end Ledger
