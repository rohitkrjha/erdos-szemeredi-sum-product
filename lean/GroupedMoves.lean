import MovingBoards

/- Operations preserving the number of moving legs. -/
set_option autoImplicit false
set_option maxHeartbeats 865000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y Z I : Type} {A : Board S X} {L : Board S Y}
    {e : X ≃ I × Y} {a : S} {D : Finset S} {n : ℕ}

def append_fixed (e : X ≃ I × Y) (Z : Type) : X × Z ≃ I × Y × Z :=
  (e.prodCongr (Equiv.refl Z)).trans (Equiv.prodAssoc I Y Z)

lemma Correspond.append (h : Correspond e A (atSite a I L)) (B : Board S Z) :
    Correspond (append_fixed e Z) (A.prod B) (atSite a I (L.prod B)) := by
  intro s x y
  change (A.rel s x.1 y.1 ∧ B.rel s x.2 y.2) ↔ _
  rw [h]
  exact and_assoc

def by_block (e : X ≃ I × Y) (n : ℕ) :
    (Fin n → X) ≃ (Fin n → I) × (Fin n → Y) where
  toFun x := (fun i => (e (x i)).1,fun i => (e (x i)).2)
  invFun p i := e.symm (p.1 i,p.2 i)
  left_inv x := by ext; simp
  right_inv p := by ext <;> simp

lemma Correspond.blocks (h : Correspond e A (atSite a I L)) (n : ℕ) :
    Correspond (by_block e n) (A.pow n) (atSite a (Fin n → I) (L.pow n)) := by
  intro s x y
  constructor
  · intro p
    exact ⟨fun hs => funext fun i => ((h _ _ _).mp (p i)).1 hs,
      fun i => ((h _ _ _).mp (p i)).2⟩
  intro p i
  exact (h _ _ _).mpr ⟨fun hs => congrFun (p.1 hs) i,p.2 i⟩

variable [NormedAddCommGroup S] [NormedSpace ℝ S] {B C : Board S X}

lemma Walk.append [Finite Z] (w : Walk D n A B C) {M : Board S Z} (hm : M.supp ⊆ D) :
    Walk D n (A.prod M) (B.prod M) (C.prod M) := by
  induction w with
  | fixed hs => exact .fixed ((Board.supp_prod ..).trans (Set.union_subset hs hm))
  | next _ ha hb hc e p q r ih =>
    exact ih.next ha hb hc (append_fixed e Z) (p.append M) (q.append M) (r.append M)

lemma Walk.blocks (w : Walk D n A B C) (m : ℕ) :
    Walk D n (A.pow m) (B.pow m) (C.pow m) := by
  induction w with
  | fixed hs => exact .fixed ((Board.supp_pow ..).trans hs)
  | next _ ha hb hc e p q r ih =>
    exact ih.next ha hb hc (by_block e m) (p.blocks m) (q.blocks m) (r.blocks m)


end
end Ledger
