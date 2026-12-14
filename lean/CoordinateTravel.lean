import MidpointSchedule

/- A simultaneous move of all the coordinates of an ordinary array. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)


variable {S X : Type} {τ : Tariff S} {n : ℕ}

lemma shared_peel (u : Fin (n+1) → S) (X : Type) :
    Correspond (peel n X) (Board.shared u X)
      (atSite (u 0) X (Board.shared (fun i : Fin n => u i.succ) X)) :=
  fun _ _ _ => ⟨fun p => ⟨p 0,fun i => p i.succ⟩,fun p i => Fin.cases p.1 (fun j => p.2 j) i⟩

lemma Travel.all [Finite X] {D : Finset S} {u v w : Fin n → S}
    (h : ∀ i, StepAlong τ (u i) (v i) (w i))
    (hu : ∀ i, u i ∈ D) (hv : ∀ i, v i ∈ D) (hw : ∀ i, w i ∈ D) :
    Travel τ D n (Board.shared u X) (Board.shared v X) (Board.shared w X) := by
  induction n with
  | zero =>
    have e : u = v := Subsingleton.elim .. 
    have t : u = w := Subsingleton.elim ..
    subst v w
    apply fixed
    exact (Board.supp_shared ..).trans (Set.range_subset_iff.mpr hu)
  | succ n ih =>
    have z := ih (u:=fun i => u i.succ) (v:=fun i => v i.succ) (w:=fun i => w i.succ)
      (fun i => h i.succ) (fun i => hu i.succ) (fun i => hv i.succ) (fun i => hw i.succ)
    exact z.next (h 0) (hu 0) (hv 0) (hw 0) (peel n X)
      (shared_peel _ _) (shared_peel _ _) (shared_peel _ _)

lemma Travel.exists [Finite X] [Nonempty (Fin n)] {u v w : Fin n → S}
    (h : ∀ i, StepAlong τ (u i) (v i) (w i)) :
    ∃ D, D.Nonempty ∧
      Travel τ D n (Board.shared u X) (Board.shared v X) (Board.shared w X) := by
  let D := Finset.univ.image u ∪ Finset.univ.image v ∪ Finset.univ.image w
  have e (i : Fin n) : u i ∈ D := Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨_,Finset.mem_univ i,rfl⟩))
  exact ⟨D,⟨_,e (Classical.arbitrary _)⟩,all h e
    (fun i => Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
    (fun i => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))⟩

end
end Ledger
