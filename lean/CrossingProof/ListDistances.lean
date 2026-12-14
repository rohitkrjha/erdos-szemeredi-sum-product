import CrossingProof.LocalChoice

/- Chapter 8. §8.3. Form the shortest distances and use the occurrence of every intermediate distance to bound the bit budget. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator.Parent

variable {V : Type} {M : ℕ} {G : Map V} {root : V → Bool} {p : V → Label M}

lemma depth_bound [Finite V] (f : V → ℕ)
    (step : ∀ v, 0 < f v → ∃ y, f v = f y + 1) (v : V) : f v < Nat.card V := by
  have reached k u (h : k ≤ f u) : ∃ x, f x = k := by
    induction u using (measure f).wf.induction with
    | h u ih =>
      rcases h.eq_or_lt with e|e
      · exact ⟨u,e.symm⟩
      obtain ⟨y,hy⟩ := step u (by omega)
      exact ih y (show f y < f u by omega) (by omega)
  choose g hg using fun i : Fin (f v+1) => reached i.val v (by omega)
  have inj : Function.Injective g := fun i j eq =>
    Fin.ext ((hg i).symm.trans ((congrArg f eq).trans (hg j)))
  simpa only [Nat.card_fin,Nat.lt_iff_add_one_le] using Nat.card_le_card_of_injective g inj

lemma exists_valid [Finite V] (hm : Nat.card V ≤ M) (hg : G.Preconn)
    (hr : ∃! x, root x = true) : ∃ p : V → Label M, Valid G root p := by
  obtain ⟨u,e,_⟩ := hr
  have walks v : ∃ k, Path G root v k := by
    refine (hg u v).induct (P := fun v => ∃ k, Path G root v k) ⟨_,.nil u e⟩ ?_
    rintro w i ⟨k,b⟩
    exact ⟨_,.step (G.adj_flip (w,i)).symm b⟩
  let d v := Nat.find (walks v)
  have path v : Path G root v (d v) := Nat.find_spec (walks v)
  have zero v (h : root v = true) : d v = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' _ (.nil _ h))
  have lip v i : d v ≤ d (G.flip (v,i)).1 + 1 := Nat.find_min' _
    (.step (G.adj_flip (v,i)) (path _))
  let down v i := d v = d (G.flip (v,i)).1 + 1
  have one v (h : root v = false) : ∃ i, down v i := by
    have a := path v
    unfold down
    generalize eq : d v = k at a ⊢
    cases a with
    | nil _ hh => simp [h] at hh
    | step w g =>
      obtain ⟨i,rfl⟩ := w
      exact ⟨i,le_antisymm (eq ▸ lip v i) (Nat.succ_le_succ (Nat.find_min' _ g))⟩
  have bound v : d v < M := by
    refine (depth_bound d ?_ v).trans_le hm
    intro y pos
    obtain ⟨i,g⟩ := one y (Bool.eq_false_iff.mpr (fun t => pos.ne' (zero _ t)))
    exact ⟨_,g⟩
  have port v : ∃ i : Port, (root v = true → i = 0) ∧
      (root v = false → down v i ∧ ∀ j, down v j → i ≤ j) := by
    cases h : root v
    · obtain ⟨i,hi,min⟩ := wellFounded_lt.has_min {i | down v i} (one v h)
      exact ⟨i,by simp,fun _ => ⟨hi,fun j g => not_lt.mp (min j g)⟩⟩
    exact ⟨0,by simp⟩
  choose q hq using port
  exact ⟨fun v => (⟨d v,bound v⟩,q v),fun v =>
    ⟨lip v,fun g => ⟨zero _ g,(hq v).1 g⟩,(hq v).2⟩⟩

end SumProductProof.Separator.Parent

end

