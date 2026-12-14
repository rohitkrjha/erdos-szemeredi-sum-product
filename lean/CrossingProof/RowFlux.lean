import CrossingProof.ClosedWords

/- Chapter 8. §8.6. The signed area along a row equals top area minus bottom area plus a wedge of the two total fluxes. This form avoids both list reversal and a separate gluing lemma. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.First

open Map
variable {m : ℕ}

lemma tile_area (t r d l : Plane) (h : t+r+d+l = 0) :
    area [t,r,d,l] = wedge t r + wedge t d + wedge r d := by
  have h' : [t,r,d].sum + [l].sum = 0 := by simpa [← add_assoc] using h
  change area ([t,r,d]++[l]) = _
  rw [area_append_closed _ _ h']
  simp [area,wedge]
  ring

def lineArea {a : ℕ} (f : Fin a → Plane) := area (List.ofFn f)
def flux {a : ℕ} (f : Fin a → Plane) := (List.ofFn f).sum

lemma row_formula (t r d l : Fin (m+1) → Plane)
    (close : ∀ i, t i+r i+d i+l i = 0)
    (edge : ∀ i : Fin m, l i.succ = -r i.castSucc)
    (endpt : r (Fin.last m) = 0) :
    flux t + flux d + l 0 = 0 ∧
    ∑ i, area [t i,r i,d i,l i] = lineArea t - lineArea d + wedge (flux t) (flux d) := by
  induction m with
  | zero =>
    have end0 : r 0 = 0 := endpt
    constructor
    · simpa [flux,List.ofFn_succ,end0] using close 0
    rw [Fin.sum_univ_one,tile_area _ _ _ _ (close 0),end0]
    simp [lineArea,flux,List.ofFn_succ,area,wedge]
  | succ m ih =>
    obtain ⟨bal,ar⟩ := ih (t ∘ Fin.succ) (r ∘ Fin.succ) (d ∘ Fin.succ) (l ∘ Fin.succ)
      (fun a => close _) (fun a => edge a.succ) endpt
    rw [Function.comp_apply,edge,Fin.castSucc_zero,← sub_eq_add_neg,sub_eq_zero] at bal
    have tail (g : Fin (m+1+1) → Plane) :
        flux g = g 0 + flux (g ∘ Fin.succ) := by
      rw [flux,List.ofFn_succ,List.sum_cons]
      rfl
    have top (g : Fin (m+1+1) → Plane) :
        lineArea g = lineArea (g ∘ Fin.succ) + wedge (g 0) (flux (g ∘ Fin.succ)) := by
      rw [lineArea,List.ofFn_succ,area_cons]
      rfl
    constructor
    · rw [tail,tail d,← close 0,← bal]
      abel
    simp only [Function.comp_apply] at ar
    rw [Fin.sum_univ_succ,tile_area _ _ _ _ (close 0),ar,top,top d,tail,tail d,← bal]
    simp only [wedge_add,add_wedge]
    rw [wedge_flip (flux (d ∘ Fin.succ)) (d 0)]
    abel

end SumProductProof.First

end

