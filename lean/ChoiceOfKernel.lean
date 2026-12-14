import SingleTileOrder
import LocalFactors

/- A local kernel may be chosen separately at each value of a shared label. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Board
noncomputable section
open Classical
open Real (log exp)

variable {S R X Y J L I K : Type} {B : Board S X} {C : Board S Y}
    {u : J → S}

lemma Pure.split_over [Field K] {g : X → K} (h : B.Pure g) {D : Finset S} (hd : B.supp ⊆ D) :
    ∃ (c : K) (v : S → X → K), (∀ s, B.At s (v s)) ∧
      ∀ x, g x = c * ∏ s ∈ D, v s x := by
  by_cases hg : g = 0
  · exact ⟨0,fun _ _ => 1,fun _ _ _ _ => rfl,fun _ => by simp [hg]⟩
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hg
  refine ⟨g z,fun s x => g (B.replace s z x) / g z,?_,fun x =>
    h.pieces hz D x (fun t ht => B.outside (fun l => ht (hd l)) _ _)⟩
  exact fun s x y he => congrArg (fun a => g a / g z) (B.get_eq s z _ _ he)

variable [Finite J] [Nonempty J]

lemma interpolate [Field K] (hu : B.supp ⊆ Set.range u)
    {g : L → X → K} (hg : ∀ i, B.Pure (g i)) :
    ∃ F : X × (J → L) → K, (B.prod (shared u L)).Pure F ∧
      ∀ i x, F (x,fun _ => i) = g i x := by
  let D := (Set.finite_range u).toFinset
  have d : B.supp ⊆ D := fun _ h => Set.Finite.mem_toFinset _ |>.mpr (hu h)
  choose c v ht he using fun i => (hg i).split_over d
  let j := Function.invFun u
  let k := Classical.arbitrary J
  refine ⟨fun w => c (w.2 k) * ∏ s ∈ D, v (w.2 (j s)) s w.1,?_,fun i x => (he i x).symm⟩
  apply Pure.mul
  · apply At.pure (s:=u k)
    exact fun _ _ h => congrArg c (h.2 k rfl)
  refine Pure.prod (f:=fun s (w : X × (J → L)) => v (w.2 (j s)) s w.1) ?_
  intro s hs
  have hsu : s ∈ Set.range u := (Set.finite_range u).mem_toFinset.mp hs
  have hj : u (j s) = s := Function.invFun_eq hsu
  apply At.pure (s:=s)
  intro w w' hw
  dsimp only
  rw [hw.2 (j s) hj.symm]
  exact ht _ s _ _ hw.1

omit [Finite J] in
lemma shared_sum [Fintype (J → L)] [Fintype L] [CommSemiring K] (f : (J → L) → K) :
    ∑ w, Ledger.shared J L K w * f w = ∑ l, f (fun _ => l) := by
  let i := Classical.arbitrary J
  have a (w : J → L) : Ledger.shared J L K w =
      ∑ l : L, if w = (fun _ => l) then 1 else 0 := by
    unfold Ledger.shared
    split
    next h =>
      have hw : w = fun _ => w i := funext fun j => h j i
      conv_rhs => rw [hw]
      have e (l : L) : (fun _ : J => w i) = (fun _ => l) ↔ w i = l :=
        ⟨fun h => congrFun h i,fun h => by rw [h]⟩
      simp [e]
    next h =>
      symm
      apply Finset.sum_eq_zero
      intro l _
      have hne : w ≠ fun _ => l := fun he => h (by rw [he];simp)
      simp [hne]
  simp only [a,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

end
end Ledger.Board
