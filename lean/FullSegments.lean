import DyadicSegments

/- Passing to the limit gives simultaneous constant-speed segments for arbitrary many specified pairs. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
variable {S R T : Type} {ι : Type*} {F : Filter ι} {q : ι → Tariff S} {p : Tariff S}

open Sum
variable {I : Type}

variable {a b x y : S} {v w : ℝ → S} {ε t s : ℝ}

lemma Approaches.arc [F.NeBot] {d : ι → ℝ} (l : Approaches q F p) (hd : Tendsto d F (𝓝 0))
    (h : ∀ i, Track (q i) a b v (d i)) : Arc p a b v := by
  refine ⟨fun t => ?_,fun t ht hs => ?_,fun t ht hs => ?_,fun t s ht hts hs => ?_⟩
  · exact le_of_tendsto_of_tendsto (l.gap _ _) (l.gap _ _)
      (Eventually.of_forall fun i => (h i).bounded t)
  · exact le_of_tendsto_of_tendsto (l.gap _ _) (tendsto_const_nhds.mul (l.gap _ _))
      (Eventually.of_forall fun i => (h i).left t ht hs)
  · exact le_of_tendsto_of_tendsto (l.gap _ _) ((tendsto_const_nhds.add hd).mul (l.gap _ _))
      (Eventually.of_forall fun i => (h i).right t ht hs)
  exact le_of_tendsto_of_tendsto (l.gap _ _) ((tendsto_const_nhds.add hd).mul (l.gap _ _))
    (Eventually.of_forall fun i => (h i).along t s ht hts hs)

namespace Tariff

theorem segments [Nonempty S] (p : Tariff S) (u v : I → S) :
    ∃ r : Tariff (S ⊕ (I × ℝ)), r.pull inl = p ∧
      ∀ i, Arc r (inl (u i)) (inl (v i)) (mark S i) := by
  choose r e h using p.grids u v
  have k (n : ℕ) (x y : S) : (r n).gap (inl x) (inl y) = p.gap x y := by
    rw [← pull_gap,e]
  have t : Limited r atTop := by
    let x := Classical.arbitrary S
    apply Limited.basepoint (inl x)
    rintro (y|⟨i,z⟩)
    · exact ⟨p.gap x y,Eventually.of_forall fun n => (k n x y).le⟩
    refine ⟨p.gap x (u i)+p.gap (u i) (v i),Eventually.of_forall fun n => ?_⟩
    exact ((r n).gap_triangle _ (inl (u i)) _).trans (add_le_add
      (k n _ _).le (((h n i).bounded z).trans_eq (k n _ _)))
  obtain ⟨G,hG,he,P,g⟩ := t.select
  have l := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  exact ⟨P,g.preserves fun A => Eventually.of_forall fun n => by rw [e],
    fun i => g.arc (l.mono_left he) fun n => h n i⟩

end Tariff

end
end Ledger
