import ZeroPenalty

/- A simultaneous midpoint prescription. An index that stays in place is allowed. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

def StepAlong {S : Type} (τ : Tariff S) (a b z : S) :=
  (b = a ∧ z = a) ∨ (τ.Mid a b z ∧ 0 < τ.gap a b)

inductive Travel {S : Type} (τ : Tariff S) (D : Finset S) : ℕ → {X : Type} → Board S X → Board S X → Board S X → Prop
  | fixed {X : Type} {A : Board S X} (hs : A.supp ⊆ D) : Travel τ D 0 A A A
  | next {n : ℕ} {X I Y : Type} [Finite I] [Finite Y] {A B C : Board S X}
      {L R M : Board S Y} {a b z : S}
      (w : Travel τ D n L R M) (way : StepAlong τ a b z) (ha : a ∈ D) (hb : b ∈ D) (hc : z ∈ D)
      (e : X ≃ I × Y) (p : Correspond e A (atSite a I L))
      (q : Correspond e B (atSite b I R))
      (r : Correspond e C (atSite z I M)) : Travel τ D (n+1) A B C

variable {S X : Type} {τ : Tariff S} {D : Finset S} {n : ℕ} {L R M : Board S X}

lemma Travel.support (w : Travel τ D n L R M) :
    L.supp ⊆ D ∧ R.supp ⊆ D ∧ M.supp ⊆ D := by
  induction w with
  | fixed hs => exact ⟨hs,hs,hs⟩
  | next _ _ ha hb hc _ p q r ih =>
    exact ⟨p.supp.trans (atSite_supp _ ha ih.1), q.supp.trans (atSite_supp _ hb ih.2.1),
      r.supp.trans (atSite_supp _ hc ih.2.2)⟩

variable {Z : Type} {A B C : Board S X}
lemma Travel.append [Finite Z] (w : Travel τ D n A B C) {M : Board S Z} (hm : M.supp ⊆ D) :
    Travel τ D n (A.prod M) (B.prod M) (C.prod M) := by
  induction w with
  | fixed hs => exact .fixed ((Board.supp_prod ..).trans (Set.union_subset hs hm))
  | next _ hw ha hb hc e p q r ih =>
    exact ih.next hw ha hb hc (append_fixed e Z) (p.append M) (q.append M) (r.append M)

lemma Travel.blocks (w : Travel τ D n A B C) (m : ℕ) :
    Travel τ D n (A.pow m) (B.pow m) (C.pow m) := by
  induction w with
  | fixed hs => exact .fixed ((Board.supp_pow ..).trans hs)
  | next _ hw ha hb hc e p q r ih =>
    exact ih.next hw ha hb hc (by_block e m) (p.blocks m) (q.blocks m) (r.blocks m)


end
end Ledger
