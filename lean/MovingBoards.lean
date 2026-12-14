import MiddleLoss

/- A list of simultaneous moves. Each step is specified up to an
equivalence respecting the three boards. This allows regrouping
powers and adding fixed legs during the induction. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y Z I : Type} {A : Board S X} {B : Board S Y} {C : Board S Z} {e : X ≃ Y}
    {D : Finset S} {a b : S} {n : ℕ}

def Correspond (e : X ≃ Y) (A : Board S X) (B : Board S Y) :=
  ∀ s x y, A.rel s x y ↔ B.rel s (e x) (e y)

lemma Correspond.forward (h : Correspond e A B) : A.Local B e :=
  fun s x y => (h s x y).mp

lemma Correspond.backward (h : Correspond e A B) : B.Local A e.symm := by
  intro s x y hr
  exact (h _ _ _).mpr (by simpa)

lemma Correspond.supp (h : Correspond e A B) : A.supp ⊆ B.supp :=
  fun _ ⟨x,y,he⟩ => ⟨e x,e y,fun i => he ((h _ _ _).mpr i)⟩

lemma Correspond.fwd [Finite X] [Finite Y] {H : Book S} {p : ℕ} {ρ t : ℝ}
    {R : S → S → Prop} {x : X → ℤ} (he : Correspond e A B) (hx : Tight H p ρ R A x t) :
    Tight H p ρ R B (x ∘ e.symm) t := hx.pull he.backward (fun _ => rfl)

lemma Correspond.bwd [Finite X] [Finite Y] {H : Book S} {p : ℕ} {ρ t : ℝ}
    {R : S → S → Prop} {x : X → ℤ} (he : Correspond e A B)
    (hx : Tight H p ρ R B (x ∘ e.symm) t) :
    Tight H p ρ R A x t := hx.pull (f:=e) he.forward (fun _ => by simp)

variable [NormedAddCommGroup S] [NormedSpace ℝ S]

inductive Walk (D : Finset S) : ℕ → {X : Type} → Board S X → Board S X → Board S X → Prop
  | fixed {X : Type} {A : Board S X} (hs : A.supp ⊆ D) : Walk D 0 A A A
  | next {n : ℕ} {X I Y : Type} [Finite I] [Finite Y] {A B C : Board S X}
      {L R M : Board S Y} {a b : S}
      (w : Walk D n L R M) (ha : a ∈ D) (hb : b ∈ D) (hc : center a b ∈ D)
      (e : X ≃ I × Y) (p : Correspond e A (atSite a I L))
      (q : Correspond e B (atSite b I R))
      (r : Correspond e C (atSite (center a b) I M)) : Walk D (n+1) A B C


variable {L R M : Board S X}

lemma Walk.support (w : Walk D n L R M) :
    L.supp ⊆ D ∧ R.supp ⊆ D ∧ M.supp ⊆ D := by
  induction w with
  | fixed hs => exact ⟨hs,hs,hs⟩
  | next _ ha hb hc _ p q r ih =>
    exact ⟨p.supp.trans (atSite_supp _ ha ih.1), q.supp.trans (atSite_supp _ hb ih.2.1),
      r.supp.trans (atSite_supp _ hc ih.2.2)⟩

lemma Walk.push [Finite X] [Finite I] (w : Walk D n L R M)
    (ha : a ∈ D) (hb : b ∈ D) (hc : center a b ∈ D) :
    Walk D (n+1) (atSite a I L) (atSite b I R) (atSite (center a b) I M) :=
  w.next ha hb hc (Equiv.refl (I × X)) (fun _ _ _ => Iff.rfl)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)


end
end Ledger
