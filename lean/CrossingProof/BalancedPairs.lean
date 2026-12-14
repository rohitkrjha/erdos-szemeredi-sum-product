import CrossingProof.OccurrenceTable

/- Chapter 8. §8.4. Pair the r-th occurrence of a port color with the r-th occurrence of its reverse. A self-reverse occurrence can be fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace Multiset

open Function
variable {I J X Y : Type*}

lemma tab_involutive [Finite I] {s : X → X} (hs : Involutive s) {f : I → X}
    (h : tab f = tab (s ∘ f)) :
    ∃ g : I → I, Involutive g ∧ ∀ i, f (g i) = s (f i) := by
  let fiber x := {i // f i = x}
  have equal (x) : Nat.card (fiber x) = Nat.card (fiber (s x)) := by
    change Nat.card {i // f i = x} = Nat.card {i // f i = s x}
    rw [← count_tab f (s x),h,count_tab]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => hs.injective.eq_iff.symm)
  let idx := (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight fun x => Finite.equivFin (fiber x))
  let rev (z : Σ x, Fin (Nat.card (fiber x))) : Σ x, Fin (Nat.card (fiber x)) :=
    ⟨s z.1,Fin.cast (equal z.1) z.2⟩
  have inv : Involutive rev := by
    rintro ⟨x,j⟩
    refine Sigma.ext (hs x) ?_
    exact (Fin.heq_ext_iff (congrArg (fun a => Nat.card (fiber a)) (hs x))).mpr rfl
  let g i := idx.symm (rev (idx i))
  have cancel (i) : idx (g i) = rev (idx i) := idx.apply_symm_apply _
  refine ⟨g,fun i => idx.injective ?_,fun i => ?_⟩
  · rw [cancel,cancel,inv]
  exact congrArg Sigma.fst (cancel i)

end Multiset

end

