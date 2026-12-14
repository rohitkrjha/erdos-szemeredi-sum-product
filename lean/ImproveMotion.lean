import SeparateMotion

/- Each of the two new tensors obeys the previous four-corner
inequality because the two auxiliary wire ends stay fixed. This
halves the error coefficient uniformly in every alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 1020000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {H : Book S} {p n : ℕ} {ρ η : ℝ} {D : Finset S} {a b : S}

lemma supp_line {S : Type} {a b : S} {D : Finset S}
    (ha : a ∈ D) (hb : b ∈ D) (I : Type) :
    (Board.wire a b I).supp ⊆ D :=
  (Board.supp_prod ..).trans (Set.union_subset
    ((Board.supp_atom ..).trans (Set.singleton_subset_iff.mpr ha))
    ((Board.supp_atom ..).trans (Set.singleton_subset_iff.mpr hb)))

lemma FourBound.improve_aux (f : FourBound H p ρ D n a b η) (hg : Geometric H)
    (hab : a ≠ b) (ha : a ∈ D) (hb : b ∈ D) (hz : center a b ∈ D)
    {Z I : Type} [Finite Z] [Fintype I] {L R M : Board S Z} (w : Walk D n L R M)
    {x : I × Z → ℤ} {h k l m : ℝ}
    (u : Tight H p ρ (withinSet D) (atSite a I L) x h)
    (v : Tight H p ρ (withinSet D) (atSite b I L) x k)
    (q : Tight H p ρ (withinSet D) (atSite a I R) x l)
    (r : Tight H p ρ (withinSet D) (atSite b I R) x m) :
    Tight H p ρ (withinSet D) (atSite (center a b) I M) x
      (mix (η/2) h k l m+H.toll D) := by
  obtain ⟨J⟩ := balance_exists I (dist_pos.mpr hab) (pivot h k l m)
  have w' := w.append (supp_line ha hb J.R)
  have h₁ := J.up_bounds hg u v
  have h₂ := J.up_bounds hg q r
  have h₃ := J.down_bounds hg u v
  have h₄ := J.down_bounds hg q r
  exact J.recover ⟨ha,hb⟩
    ((f w' h₁.1 h₁.2 h₂.1 h₂.2).mono (mix_up ..))
    ((f w' h₃.1 h₃.2 h₄.1 h₄.2).mono (mix_down ..))
    ⟨_,hz⟩ (atSite_supp _ hz w'.support.2.2) (withinSet.inside D)


lemma FourBound.improve (f : FourBound H p ρ D n a b η) (hg : Geometric H)
    (hab : a ≠ b) (ha : a ∈ D) (hb : b ∈ D) (hz : center a b ∈ D) :
    FourBound H p ρ D n a b (η/2) := by
  intro Z I _ _ L R M w x h k l m u v q r
  let _ := Fintype.ofFinite I
  apply Tight.group_limit (G:=H.toll D)
  intro j
  rw [← mix_scale]
  exact f.improve_aux hg hab ha hb hz (w.blocks j)
    (u.group j) (v.group j) (q.group j) (r.group j)


end
end Ledger
