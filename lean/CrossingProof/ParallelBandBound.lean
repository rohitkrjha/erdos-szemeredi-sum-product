import CrossingProof.BandFlux
import CrossingProof.AreaPerPanel

/- Chapter 8. §8.6. The number of constraints counts oriented cables, independent of thickness. When the horizontal totals vanish, the panel areas split up and cancel pairwise. -/
set_option autoImplicit false
set_option maxHeartbeats 1510000
noncomputable section
open Classical
namespace SumProductProof.First.Library.Pages

open Map
variable {s : Scale} {B : Library s} {x : s.Input} {t : B.Job x} (P : B.Pages t)

abbrev track (p : s.pid) (a : Fin s.L) (j : Fin s.n) : Dart (Sigma P.V) := embedDart p (P.plug p (a,j))
def current (u : Dart (Sigma P.V) → Plane) (p a) := lineArea fun j => u (P.track p a j)

lemma split_area {u : Dart (Sigma P.V) → Plane} (g : P.graph.Flow [] u)
    (p) (e : ∀ a, ∑ j, (u (P.track p a j)).1 = 0) :
    totalArea (u ∘ embedDart p) = ∑ a, P.current u p a := by
  rw [(P.disk p).disk _ (restricted g p),List.map_ofFn]
  exact grouped (P.evalAt u p) (zero_head g p) e

lemma cancel {u : Dart (Sigma P.V) → Plane} (g : P.graph.Flow [] u) (a) :
    ∑ p, P.current u p a = 0 := by
  let e : Equiv.Perm s.pid := (show Function.Involutive (s.neighbor · a) from
    fun p => s.neighbor_neighbor p a).toPerm
  apply neg_eq_self.mp
  rw [← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv e
  intro p
  exact (switch (fun j => u (P.track p a j)) (fun j => u (P.track (s.neighbor p a) a j))
    (band_end g p a)).symm

lemma limited : P.graph.Limited (s.N*s.L) := by
  let e : (s.pid × Fin s.L) ≃ Fin (s.N*s.L) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod,s.pid_card,Fintype.card_fin])
  let test : (Dart (Sigma P.V) → ℚ) →ₗ[ℚ] (Fin (s.N*s.L) → ℚ) :=
    { toFun f k := ∑ j, f (P.track (e.symm k).1 (e.symm k).2 j)
      map_add' := by intros; funext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; funext; simp [Finset.mul_sum] }
  refine ⟨test,fun u g v => ?_⟩
  have eq (p a) : ∑ j, (u (P.track p a j)).1 = 0 := by
    have w := congrFun v (e (p,a))
    simpa [test] using w
  rw [totalArea_sigma]
  simp_rw [fun p => P.split_area g p (eq p)]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun a _ => P.cancel g a

lemma sparse : P.graph.Sparse (s.N*s.L) := P.limited.sparse

end SumProductProof.First.Library.Pages

end

