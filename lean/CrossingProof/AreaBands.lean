import CrossingProof.ArrayBoundary

/- Chapter 8. §8.6. Area is additive over consecutive bands whose total horizontal coordinates vanish. Reversing a band and negating its values reverses its area. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.First

open Map

lemma vertical_append (L : List (List Plane)) (h : ∀ b ∈ L, b.sum.1 = 0) :
    L.flatten.sum.1 = 0 ∧ area L.flatten = (L.map area).sum := by
  induction L with
  | nil => constructor <;> rfl
  | cons b L ih =>
    have hb := h b List.mem_cons_self
    obtain ⟨ht,ha⟩ := ih fun a e => h a (List.mem_cons_of_mem _ e)
    rw [List.flatten_cons,List.sum_append,Prod.fst_add,hb,ht,zero_add,area_append,ha]
    simp [-List.sum_flatten,wedge,hb,ht]

lemma units_zero (n : ℕ) : area (List.replicate n (0 : Plane)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,area_cons,ih]; simp [wedge]

lemma reverse_neg (l : List Plane) : area l.reverse = -area l := by
  induction l with
  | nil => simp [area]
  | cons a l ih =>
    rw [List.reverse_cons,area_append,ih,List.sum_reverse,List.sum_singleton,
      wedge_flip _ a,area_cons]
    simp [area,wedge]
    ring

lemma switch {n : ℕ} (f g : Fin n → Plane) (h : ∀ j, g j.rev = -f j) :
    lineArea g = -lineArea f := by
  have e : (List.ofFn g).reverse = List.ofFn (fun j => -f j) := by
    apply List.ext_getElem
    · simp
    intro i h₁ h₂
    rw [List.getElem_reverse,List.getElem_ofFn,List.getElem_ofFn,← h]
    apply congrArg g
    apply Fin.ext
    simp [Fin.rev]
    omega
  have a := reverse_neg (List.ofFn g)
  rw [e] at a
  have z : lineArea f = -lineArea g := (opposite f).symm.trans a
  rw [z,neg_neg]

end SumProductProof.First

end

