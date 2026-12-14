import CrossingProof.WholeTree
import CrossingProof.Expose

/- Chapter 8. §8.3. Route the exposed values along the selected tree and put zero on every unused edge. The order and routing depend only on the part. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map

variable {V : Type} {G : Map V}

def project (p : Dart V → Prop) [DecidablePred p] : Route.Endo V where
  toFun x d := if p d then x d else 0
  map_add' _ _ := by funext d;by_cases h : p d <;> simp [h]
  map_smul' _ _ := by funext d;by_cases h : p d <;> simp [h]

lemma exists_routing [Finite V] (conn : G.Preconn)
    (p : Dart V → Prop) (fixed : ∀ d, p d → G.flip d = d) :
    ∃ l, l.Nodup ∧ (∀ d, d ∈ l ↔ p d) ∧ Nonempty (G.Routing l) := by
  let _ := Fintype.ofFinite V
  obtain ⟨l,R,h⟩ := Route.whole conn
  let b := l.filter (p ·)
  have mem d : d ∈ b ↔ p d := by
    simp only [b,List.mem_filter,decide_eq_true_eq]
    exact and_iff_right_of_imp fun e => by
      by_contra no
      exact (h.used _ (Finset.mem_univ _) no).2 (fixed _ e)
  let z := project p
  have form x d : z x d = if p d then x d else 0 := rfl
  have zero x : (l.map (z x)).sum = (b.map x).sum := sum_map_ite_filter p _ _
  refine ⟨b,h.nodup.filter _,mem,⟨R.comp z,?_,?_,?_⟩⟩
  · intro x d hd
    exact (h.agree _ _ (.inr (List.mem_filter.mp hd).1)).trans (ite_eq_left ((mem d).mp hd))
  · intro x hx
    refine ⟨fun v => h.balance _ ((zero x).trans hx) v (Finset.mem_univ _),?_⟩
    intro d hd
    have nd := mt (mem d).mpr hd
    have ne : ¬ p (G.flip d) := fun g =>
      nd (by rwa [show d = G.flip d from (G.flip_flip d).symm.trans (fixed _ g)])
    exact h.skew (z x) d (by rw [form,form,ite_eq_right ne,ite_eq_right nd,neg_zero])
  intro x y hx hy
  rw [totalArea_eq]
  apply (h.formula _ _ ((zero x).trans hx) ((zero y).trans hy)).trans
  have key : pair (z x) (z y) = (fun d => if p d then pair x y d else 0) := by
    funext d
    unfold pair
    rw [form,form]
    split <;> rfl
  rw [key]
  exact area_map_ite_filter p l _

lemma order_boundary [Finite V] (conn : G.Preconn) (p : Dart V → Prop)
    (fixed : ∀ d, p d → G.flip d = d) :
    ∃ (k : ℕ) (stub : Fin k → Dart V), Function.Injective stub ∧
      (∀ d, d ∈ Set.range stub ↔ p d) ∧ G.OpenLift (List.ofFn stub) := by
  obtain ⟨l,hl,mem,⟨R⟩⟩ := exists_routing conn p fixed
  refine ⟨_,l.get,hl.injective_get,fun d => ?_,?_⟩
  · rw [← mem];exact List.mem_iff_get.symm
  rw [List.ofFn_get]
  exact R.lift hl

end SumProductProof.Map

end

