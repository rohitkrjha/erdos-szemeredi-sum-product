import WholeProducts

/- Chapter 7. Obtain one uniform trace model for all sufficiently long words after the initial simulation has been fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1770000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable {e : ℕ × Tile S} {D : Finset (ℕ × Tile S)} {H G : Graded S}
  {A B K E δ γ ε t τ : ℝ} {s m : ℕ}

lemma Uniform.full (h : Uniform D g C w K B E δ) (hw : 0 < w) (ht : 0 < τ)
    (q : ∀ᶠ l : ℕ in atTop, ∃ m, Errors d l m E δ) :
    ∃ H, Rated H C (tax g) ∧ ∃ b, Full D H d w g.γ K B b τ := by
  obtain ⟨G,hG,c,p⟩ := h.short hw d
  obtain ⟨l,hl,H,hH,b,u⟩ := ((eventually_gt_atTop (0:ℕ)).and (h.long hw ht q)).exists
  obtain ⟨L,hL⟩ := Word.chunks D l hl
  have t : Rated (H ∪ G) C (tax g) :=
    fun e he => (Finset.mem_union.mp he).elim (hH e) (hG e)
  refine ⟨H ∪ G,t,max b c,?_⟩
  filter_upwards [finish_rates h.1 ht b c L] with n hn x hx
  obtain ⟨a,j,y,z,en,ex,hy,hz,hj⟩ := hL hx
  have i := p.word hz
  rw [one_mul,pow_one] at i
  have v := u.word hy
  rw [zero_mul] at v
  have w := (v.enlarge (show H ⊆ H ∪ G from Finset.subset_union_left) le_rfl le_rfl le_rfl).join
    (i.enlarge Finset.subset_union_right le_rfl le_rfl le_rfl)
  rw [← en,← ex,zero_add] at w
  obtain ⟨s,t,r⟩ := hn _ _ en hj
  exact w.enlarge (Finset.Subset.refl _) s t r

theorem Ready.full (h : Ready D g C w K) (hw : 0 < w) (ht : 0 < τ) (B : ℝ) :
    ∃ (E δ : ℝ) (d : ℕ), B ≤ E ∧ δ ≤ 1 ∧
      (∀ᶠ n : ℕ in atTop, ∃ m, Errors d n m E δ) ∧
      ∃ H, Rated H C (tax g) ∧ ∃ b, Full D H d w g.γ K B b τ := by
  obtain ⟨E,δ,u⟩ := h.uniform B
  obtain ⟨d,q⟩ := shifts E δ u.2.2.2.1
  exact ⟨E,δ,d,u.2.1,u.2.2.2.2.1,q,u.full hw ht q⟩

end Ledger.Lift

end

