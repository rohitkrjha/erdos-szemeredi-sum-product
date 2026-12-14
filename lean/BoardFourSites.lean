import PlaneSource

/- A product of four independent coordinate groups. The four
placements may coincide. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace FourSites
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

variable {X Y U V : Type}

def quad (a b c d : Plane) (X Y U V : Type) : Board Plane (X × Y × U × V) :=
  (Board.atom a X).prod ((Board.atom b Y).prod ((Board.atom c U).prod (Board.atom d V)))

lemma on_sites {s : Finset Plane} {a b c d : Plane}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) :
    (quad a b c d X Y U V).supp ⊆ s := by
  rintro z ⟨x,y,h⟩
  by_contra hz
  exact h ⟨fun e => (hz (e.symm ▸ ha)).elim,fun e => (hz (e.symm ▸ hb)).elim,
    fun e => (hz (e.symm ▸ hc)).elim,fun e => (hz (e.symm ▸ hd)).elim⟩

lemma pull {K : Type} [CommSemiring K] {R S : Type} [Finite R]
    {L : Board Plane R} {M : Board Plane S} {f : S → R} {g : S → K}
    {t : R → K} {u : S → K} (hf : M.Local L f) (hg : M.Pure g)
    (he : ∀ z, u z = t (f z) * g z) : L.Res t M u := by
  rw [funext he]
  exact Board.res_pull_mul t hf hg

lemma contract {K : Type} [CommSemiring K] {R S E : Type} [Finite R] [Fintype E]
    {L : Board Plane R} {M : Board Plane S} {N : Board Plane E}
    {f : S × E → R} {g : S × E → K} {t : R → K} {u : S → K}
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g)
    (he : ∀ z, u z = ∑ e, t (f (z,e)) * g (z,e)) : L.Res t M u := by
  rw [funext he]
  exact Board.res_pull_contract t hf hg

end
end FourSites
