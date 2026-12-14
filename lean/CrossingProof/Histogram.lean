import CrossingProof.ClusterEdges

/- Chapter 8. §8.3. Directed multiplicities give both the external degree and the histogram needed by the local tests. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator

open Finset
variable {V I : Type} [DecidableEq I] [Fintype V] {G : Map V} {p n : V → I} {Q : ℕ} {f : I → I}

def vol (p : V → I) (i : I) := ∑ v, if p v = i then 1 else 0

def wt (G : Map V) (p : V → I) (i j : I) : ℕ :=
  ∑ d : Dart V, if p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j then 1 else 0

lemma vol_card (p : V → I) (i) : vol p i = Nat.card {v // p v = i} := by
  simp [vol,Nat.card_eq_fintype_card,Fintype.card_subtype]

lemma wt_symm (G : Map V) (p : V → I) (i j : I) : wt G p i j = wt G p j i := by
  refine Fintype.sum_equiv G.involutive.toPerm _ _ (fun d => ?_)
  change _ = if p (G.flip d).1 = j ∧ j ≠ i ∧ p (G.flip (G.flip d)).1 = i then _ else _
  simp only [Map.flip_flip]
  exact if_congr (by rw [ne_comm];tauto) rfl rfl

lemma dart_of_pos {i j} (h : 0 < wt G p i j) :
    ∃ d, p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j := by
  by_contra no
  apply h.ne'
  exact sum_eq_zero fun d _ => ite_eq_right (not_exists.mp no d)

variable [Fintype I]

def degree (G : Map V) (p : V → I) (i) := ∑ j, wt G p i j

def load (G : Map V) (p : V → I) (Q : ℕ) (i) := Q * degree G p i + vol p i

lemma hist (G : Map V) (p : V → I) (i : I) (P : I → Prop) [DecidablePred P] :
    (∑ j, if P j then wt G p i j else 0) =
      ∑ v, if p v = i then
        ∑ t : Port, if i ≠ p (G.flip (v,t)).1 ∧ P (p (G.flip (v,t)).1) then 1 else 0
      else 0 := by
  unfold wt
  rw [← sum_filter,sum_comm,Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  by_cases e : p v = i
  · rw [ite_eq_left e]
    apply sum_congr rfl
    intro t _
    rw [sum_filter,sum_eq_single_of_mem (p (G.flip (v,t)).1) (mem_univ _)]
    · by_cases hp : P (p (G.flip (v,t)).1) <;> simp [hp,e]
    exact fun j _ h => by simp [Ne.symm h]
  simp [e]

lemma degree_eq (G : Map V) (p : V → I) (i) :
    degree G p i = ∑ v, if p v = i then
      ∑ t : Port, if p v ≠ p (G.flip (v,t)).1 then 1 else 0
      else 0 := by
  simpa +contextual [degree] using hist G p i (fun _ => True)

end SumProductProof.Separator

end

