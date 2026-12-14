import CrossingProof.DiskPotentials

/- Chapter 8. §8.3. Rank-nullity translates the area identity to Euler's equality on the surface with cuts, together with the cyclic order of marks. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Euler.Net

open Function Module
variable {V : Type} {b : ℕ} (N : Net V b)

private lemma onto_iff {U W : Type} [AddCommGroup U] [AddCommGroup W]
    [Module ℚ U] [Module ℚ W] [FiniteDimensional ℚ U] [FiniteDimensional ℚ W]
    (f : U →ₗ[ℚ] W × ℚ) (inj : Injective f) :
    Surjective f ↔ finrank ℚ U = finrank ℚ W + 1 := by
  rw [← finrank_self ℚ, ← finrank_prod]
  constructor
  · intro h
    exact (LinearEquiv.ofBijective f ⟨inj,h⟩).finrank_eq
  intro h
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp inj

variable [NeZero b] [Fintype V]

lemma criterion : N.g.Disk N.boundary ↔
    (finrank ℚ N.faces + Nat.card V = finrank ℚ N.edges + 1) ∧
      ∀ c : N.faces, N.Follows c.val := by
  rw [N.disk_iff]
  apply and_congr_left'
  have rank := N.balance.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr N.balance_surjective,finrank_top,finrank_pi,
    ← Nat.card_eq_fintype_card] at rank
  rw [onto_iff (U:=N.faces) (W:=LinearMap.ker N.balance) _ N.anchored_injective]
  omega

end SumProductProof.Map.Euler.Net

end

