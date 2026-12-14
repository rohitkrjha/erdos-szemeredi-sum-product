import CrossingProof.RootBits

/- Chapter 8. §8.4. Ignore nonterminals in the terminal data. The resulting multiset carries all input restrictions including the root count. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

variable {X Y V D : Type} {b : ℕ}
variable (t : X → Option (Fin b)) (β : X → Bool)

def observations (m : Multiset X) : Multiset (Fin b × Bool) :=
  m.bind fun x => (t x).elim 0 fun i => {(i,β x)}

lemma mem_observations (m : Multiset X) (i : Fin b) (a : Bool) :
    (i,a) ∈ observations t β m ↔ ∃ x ∈ m, t x = some i ∧ β x = a := by
  rw [observations,Multiset.mem_bind]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  cases t x <;> simp [eq_comm]

lemma observations_eq_zero (m : Multiset X) :
    observations t β m = 0 ↔ ∀ x ∈ m, t x = none := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  constructor
  · intro h x hx
    cases e : t x with
    | none => rfl
    | some i => exact (h (i,β x) ((mem_observations ..).mpr ⟨x,hx,e,rfl⟩)).elim
  rintro h ⟨i,y⟩ g
  obtain ⟨x,hx,e,_⟩ := (mem_observations ..).mp g
  rw [h x hx] at e
  cases e

lemma count_observations (m : Multiset X) (i : Fin b) :
    ((observations t β m).map Prod.fst).count i = (m.map t).count (some i) := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons x m ih =>
    unfold observations at *
    rw [Multiset.cons_bind,Multiset.map_add,Multiset.count_add,ih]
    cases e : t x <;> simp [e,Multiset.count_cons,Multiset.count_singleton,add_comm]

lemma observations_map (m : Multiset Y) (f : Y → X) :
    observations t β (m.map f) = observations (t ∘ f) (β ∘ f) m :=
  Multiset.bind_map ..

lemma observations_tab [Finite V] (f : V → X) :
    observations t β (Multiset.tab f) =
      observations (t ∘ f) (β ∘ f) (Multiset.tab id) := by
  rw [← observations_map,Multiset.map_tab]; rfl

lemma observations_bind (m : Multiset Y) (f : Y → Multiset X) :
    observations t β (m.bind f) = m.bind (fun y => observations t β (f y)) :=
  Multiset.bind_assoc ..

namespace Knit
variable (L : Knit b D) {x : Fin b → Bool}
def obs (m : Multiset L.R) := observations L.terminal L.bit m
def terms (m : Multiset L.R) := (L.obs m).card
lemma roots_obs (m : Multiset L.R) :
    L.roots m = ((L.obs m).map Prod.fst).count ⟨0,L.pos⟩ := (count_observations ..).symm

lemma valid_obs (m : Multiset L.R) :
    L.Valid x m ↔ Bal L.sock m ∧ ((L.obs m).map Prod.fst).count ⟨0,L.pos⟩ = 1 ∧
      ∀ i y, (i,y) ∈ L.obs m → y = x i := by
  rw [← roots_obs]
  simp only [obs,mem_observations]
  constructor
  · refine fun h => ⟨h.bal,h.roots,?_⟩
    rintro i _ ⟨r,hr,e,rfl⟩
    exact h.exposes r hr i e
  exact fun ⟨h,a,f⟩ => ⟨h,a,fun r hr i e => f i _ ⟨r,hr,e,rfl⟩⟩

lemma terms_zero (m : Multiset L.R) : L.terms m = 0 ↔ ∀ r ∈ m, L.terminal r = none := by
  rw [terms,obs,Multiset.card_eq_zero,observations_eq_zero]

lemma Valid.terms {L : Knit b D} {m : Multiset L.R} (a : L.Valid x m) : L.terms m = b := by
  have e : (L.obs m).map Prod.fst = Finset.univ.val := by
    obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
    obtain ⟨G,g⟩ := a.exists_match rfl
    apply Multiset.ext.mpr
    intro i
    rw [obs,count_observations,Multiset.map_tab,Multiset.count_tab]
    obtain ⟨v,h,u⟩ := (a.sound rfl g).2.each i
    simp
    exact Fintype.card_eq_one_iff.mpr ⟨⟨v,h⟩,fun y => Subtype.ext (u y y.2)⟩
  simpa [Knit.terms] using congrArg Multiset.card e

lemma terms_bind (m : Multiset X) (f : X → Multiset L.R) :
    L.terms (m.bind f) = (m.map (fun i => L.terms (f i))).sum := by
  rw [terms,obs,observations_bind,Multiset.card_bind]
  rfl
lemma mass_bind (q : ℕ) (m : Multiset X) (f : X → Multiset L.R) :
    L.mass q (m.bind f) = (m.map (fun i => L.mass q (f i))).sum := by
  rw [mass,Multiset.map_bind,Multiset.sum_bind]
  rfl
lemma cost_bind (m : Multiset X) (f : X → Multiset L.R) :
    L.cost (m.bind f) = (m.map (fun i => L.cost (f i))).sum := by
  rw [cost,Multiset.map_bind,Multiset.sum_bind]
  rfl
end Knit

end SumProductProof

end

