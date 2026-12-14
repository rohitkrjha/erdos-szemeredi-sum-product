import CrossingProof.AnnotatedRow

/- Chapter 8. §8.6. For the canonical matching there is exactly one assignment of labels. Its actual environments give balanced annotated rows and the required partition bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1660000
noncomputable section
open Classical
namespace SumProductProof.First.Annotation

variable {s : Scale} {B : Library s} {x : s.Input} {M R K : ℕ}
  (P : Annotation B M R K) 

variable {t : B.Job x} (Q : B.Pages t)

lemma labels : ∃! c : Sigma Q.V → P.scheme.alphabet, ∀ v, P.scheme.test
    (Q.graph.env (fun w => ((P.name ∘ Q.row) w,c w)) v) :=
  P.scheme.valid Q.graph (P.name ∘ Q.row) (P.name.injective.comp Q.inject)
def tags := (P.labels Q).exists.choose

lemma good (v) :
    P.scheme.test (Q.graph.env (fun w => (P.name (Q.row w), P.tags Q w)) v) :=
  (P.labels Q).exists.choose_spec v

def colored (v : Sigma Q.V) : P.Color := (Q.row v,P.tags Q v)
def fill (v : Sigma Q.V) : P.Row :=
  ⟨Q.graph.env (P.colored Q) v, Q.lays v, P.good Q v⟩

lemma filled : Q.graph.Match (onPorts P.wire (P.fill Q)) :=
  Q.graph.match_env_of (P.colored Q)

def bag := Multiset.tab (P.fill Q)

lemma balanced : Bal P.wire (P.bag Q) := bal_tab.mpr ⟨_,P.filled Q⟩
lemma erases : P.erase (P.bag Q) = B.rows t := by
  rw [erase,bag,Multiset.map_tab,← Q.row_tab]
  rfl

lemma cut : Cut Q.graph (P.name ∘ Q.row) (P.key ∘ P.fill Q) R K :=
  P.scheme.cut _ _ (P.name.injective.comp Q.inject) _ (P.good Q)

lemma filled_unique (g : Sigma Q.V → P.Row) (h : P.plain ∘ g = Q.row)
    (m : Q.graph.Match (onPorts P.wire g)) : g = P.fill Q := by
  have gt : (fun w => (g w).val.self.2) = P.tags Q := by
    apply (P.labels Q).unique _ (P.good Q)
    rw [← h]
    exact valid_labels m
  have eq : (fun w => (g w).val.self) = P.colored Q :=
    funext fun v => Prod.ext (congrFun h v) (congrFun gt v)
  funext v
  apply Subtype.ext
  rw [env_eq m v,eq]
  rfl

end SumProductProof.First.Annotation

end

