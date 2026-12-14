import CrossingProof.ProfileBijection
import CrossingProof.ProfileExpansion

/- Chapter 8. §8.7. Summing over the profiles and expanding each product gives the original signed sum exactly. This identity precedes any approximation by the compressed kits. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Classical
namespace SumProductProof.Second

lemma finite_sigma {U : Type} [Finite U] {V : U → Type} [∀ i, Finite (V i)] (a : (Σ i, V i) → ℝ) :
    (∑ᶠ u, a u) = ∑ᶠ i, ∑ᶠ j, a ⟨i,j⟩ := by
  let := Fintype.ofFinite U
  let e (i : U) := Fintype.ofFinite (V i)
  simp only [finsum_eq_sum_of_fintype,Fintype.sum_sigma]

namespace Book
variable {s : Scale} [s.Ample] (B : Book s)

theorem profile_identity {P : B.Panels} (e : B.correct P) (x : s.Input) :
    B.A.val x = B.total P x := by
  let cost (z : B.Family x) := B.A.term (B.assemble z).val
  have eq : B.A.val x = ∑ᶠ z, cost z := by
    exact sum_on_support B.assemble (B.bijective x).1 (fun _ => rfl) (fun t _ => (B.bijective x).2 t)
  rw [eq,finite_sigma,total]
  exact finsum_congr fun p => (p.val.price_sum e).symm

end Book

end SumProductProof.Second

end

