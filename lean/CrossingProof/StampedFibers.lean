import CrossingProof.StampedRows
import CrossingProof.RootBits

/- Chapter 8. §8.6. Cut the multiset at each address. The exposed words determine the setting, so different jobs cannot collapse to the same pile of records. -/
set_option autoImplicit false
set_option maxHeartbeats 1490000
noncomputable section
open Classical
namespace SumProductProof.First.Library

variable {s : Scale} (B : Library s) {x : s.Input}

lemma map_pile {I A C : Type} (f : A → C) (z : I → Multiset A) (u : Finset I) :
    (∑ i ∈ u, z i).map f = ∑ i ∈ u, (z i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) _ _

lemma select_pile {I A : Type} (P : A → Prop) [DecidablePred P]
    (z : I → Multiset A) (u : Finset I) :
    (∑ i ∈ u, z i).filter P = ∑ i ∈ u, (z i).filter P := by
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u e ih => rw [Finset.sum_insert e,Finset.sum_insert e,Multiset.filter_add,ih]

def pile (m : Multiset B.Row) (p : s.pid) :=
  (m.filter (fun r => r.1.1 = p)).map Prod.snd

lemma pile_rows (t : B.Job x) (p : s.pid) : B.pile (B.rows t) p = (t.2 p).rows := by
  rw [pile,rows,select_pile,Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
  · rw [Multiset.filter_map,Multiset.map_map]
    simp [head]
  intro q _ ne
  rw [Multiset.filter_map]
  simp [head,ne]

lemma rows_injective (x : s.Input) : Function.Injective (B.rows (x:=x)) := by
  rintro ⟨a,f⟩ ⟨a',g⟩ eq
  have e (p) : (f p).rows = (g p).rows :=
    (B.pile_rows ⟨a,f⟩ p).symm.trans ((congrArg (B.pile · p) eq).trans (B.pile_rows ⟨a',g⟩ p))
  have same : a = a' := by
    apply s.inject_words x
    funext p
    have h := (f p).valid
    have h' := (g p).valid
    rw [← e] at h'
    have ne : (f p).rows ≠ 0 := by
      intro z
      simpa [Knit.roots,z] using h.roots
    exact (Knit.existsUnique_valid h.bal h.roots.le ne).unique h h'
  subst a'
  exact congrArg (Sigma.mk a) (funext fun p => Knit.Cfg.ext (e p))

end SumProductProof.First.Library

end

