import CrossingProof.ColorLabels

/- Chapter 8. §8.6. Reindex any claimed annotated multiset by the original panel vertices. The canonical map and its unique separator labeling force all neighbor data as well. -/
set_option autoImplicit false
set_option maxHeartbeats 1660000
noncomputable section
open Classical
namespace SumProductProof.First.Annotation

variable {s : Scale} {B : Library s} {x : s.Input} {M R K : ℕ}
  (P : Annotation B M R K) 

variable {t : B.Job x} (Q : B.Pages t)

lemma reindex (m : Multiset P.Row) (e : P.erase m = B.rows t) :
    ∃ g : Sigma Q.V → P.Row, Multiset.tab g = m ∧ P.plain ∘ g = Q.row := by
  obtain ⟨V,fin,f,rfl⟩ := Multiset.exists_tab m
  rw [erase,Multiset.map_tab,← Q.row_tab] at e
  obtain ⟨a,k⟩ := Multiset.tab_eq_iff.mp e.symm
  exact ⟨f ∘ a, Multiset.tab_reindex a f, funext fun v => (k v).symm⟩

lemma forces (m : Multiset P.Row) (bal : Bal P.wire m) (e : P.erase m = B.rows t) :
    m = P.bag Q := by
  obtain ⟨g,rfl,h⟩ := P.reindex Q m e
  obtain ⟨H,hH⟩ := bal_tab.mp bal
  have la := layout hH
  rw [h] at la
  have eq := Q.unique H la
  subst H
  exact congrArg Multiset.tab (P.filled_unique Q g h hH)

lemma bag_sound (h : B.Feasible) (a : B.accepted t) : P.Sound x (P.bag Q) :=
  ⟨P.balanced Q,by rw [P.erases]; exact (B.check_rows h t).mpr a⟩

lemma covered (m : Multiset P.Row) (h : P.Sound x m) :
    ∃ (j : B.Job x) (A : B.Pages j), B.accepted j ∧ m = P.bag A := by
  obtain ⟨j,e,a⟩ := extract h
  obtain ⟨A⟩ := B.pages j
  exact ⟨j,A,a,P.forces A m h.1 e.symm⟩

end SumProductProof.First.Annotation

end

