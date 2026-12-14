import SelectTilt

/- Produce the four sites with the simultaneous estimates. The
directions in the drawing may be chosen after fixing g. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
namespace Ledger.Placement
noncomputable section
open Classical
open Real (log exp)

open Bend
variable [F : Drawing] {g t : ℝ}

lemma AL (t : ℝ) : dist A (L t) = ‖axisX + t • axisY‖ := by
  simp only [A,L,pt,zero_smul,zero_add,one_smul,dist_zero_left]

lemma MT (g t : ℝ) : dist (M t) (T g) = ‖g • axisX - t • axisY‖ := by
  rw [dist_comm,M,T,pt,pt,dist_eq_norm]
  congr 1
  module

lemma saving_from_profit (hg : 1 ≤ g) (t : ℝ) :
    profit F.source axisX axisY g t ≤
      width (sites g t) + width (tri t) - fee t - dist A (T g) := by
  have hs : ({A,L t,T g} : Finset Plane) ⊆ sites g t := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp
  have hm := ready.mono (Finset.insert_nonempty ..) hs
  rw [AT hg,fee,dist_comm (M t),LM,AL]
  suffices he : profit F.source axisX axisY g t =
      width {A,L t,T g} + width (tri t) - (‖axisX + t • axisY‖+1) - (2+g) by
    rw [he]
    gcongr
  simp only [profit,tri,A,L,M,T,pt,zero_smul,add_zero,one_smul]

lemma benefit (hp : 1 ≤ g) (S : Sample axisX axisY g t flare)
    (h : flare/20 ≤ profit F.source axisX axisY g t) : Advantage g t := by
  refine ⟨S.positive,S.limit,?_,?_,?_⟩
  · rw [AL,AL,neg_smul,← sub_eq_add_neg]
    have h1 := S.low
    rw [excess,one_smul] at h1
    linarith only [h1]
  · rw [MT,MT,neg_smul,sub_neg_eq_add]
    have h2 := S.far
    rw [excess] at h2
    linarith only [h2]
  · linarith only [h.trans (saving_from_profit hp t)]

omit F in
theorem choose (q : Source) (j : ℕ) {g z : ℝ} (hg : g = 2*2^j) (hz : 0 < z) :
    ∃ F : Drawing, ∃ t : ℝ, 0 < t ∧ t ≤ z ∧ @Advantage F g t := by
  have hp : 1 ≤ g := by
    rw [hg]
    exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by norm_num))
  obtain ⟨u,v,t,b,ht,ht',s⟩ := Bend.sample q j hg hz
  obtain ⟨x,y,S,hp'⟩ := Bend.orient (A:=q) s hp
  let D : Drawing := ⟨q,x,y,S.unit,S.axis,b⟩
  exact ⟨D,t,ht,ht',@benefit D g t hp S hp'⟩

end
end Ledger.Placement
