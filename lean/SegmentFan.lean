import StrictSecants
import ThirdVertex

/- The one-dimensional secant estimate persists throughout a neighborhood of the base point. -/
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

variable {z : S} {k L : ℝ}

lemma interior_eventually {u : ι → ℝ} (hu : Tendsto u F (𝓝 t))
    (ht : 0 < t) (hj : t < 1) : ∀ᶠ i in F, 0 < u i ∧ u i < 1 :=
  (hu.eventually (lt_mem_nhds ht)).and (hu.eventually (gt_mem_nhds hj))

lemma Track.continuous_distance {u : ι → ℝ} (l : Arc p a b v) (z : S)
    (hu : Tendsto u F (𝓝 t)) (ht : 0 < t) (hj : t < 1) :
    Tendsto (fun i => p.gap (v (u i)) z) F (𝓝 (p.gap (v t) z)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have g := ((hu.sub_const t).abs).mul_const (p.gap a b)
  simp only [sub_self,abs_zero,zero_mul] at g
  refine squeeze_zero' (Eventually.of_forall fun i => dist_nonneg) ?_ g
  filter_upwards [interior_eventually hu ht hj] with i hi
  rw [Real.dist_eq,← l.distance hi.1.le hi.2.le ht.le hj.le]
  simpa using p.gap_diff (v (u i)) z (v t) z

lemma GoodSlope.persist {u : ι → ℝ} (h : GoodSlope p a b z v k t)
    (l : Arc p a b v) (hu : Tendsto u F (𝓝 t)) :
    ∀ᶠ i in F, GoodSlope p a b z v k (u i) := by
  obtain ⟨ha,hb,hx,hy⟩ := h
  have g := l.continuous_distance z hu ha hb
  have k₁ := ((hu.mul_const k).add g).eventually (lt_mem_nhds hx)
  have k₂ := (((hu.const_sub 1).mul_const k).add g).eventually (lt_mem_nhds hy)
  filter_upwards [interior_eventually hu ha hb,k₁,k₂] with i hi l r
  exact ⟨hi.1,hi.2,l,r⟩

structure Fan extends Bend where
  k : ℝ
  nn : 0 ≤ k
  short : k < p.gap a b
  stable : GoodSlope p a b z v k t
  ray : ℝ → ℝ → S
  vertical (s : ℝ) : Arc p (v s) z (ray s)

lemma Bend.fill (d : Bend) : Nonempty Fan := by
  let : Nonempty d.S := ⟨d.a⟩
  obtain ⟨q,e,h⟩ := d.p.segments d.v (fun _ => d.z)
  have a := d.inside.map e
  have b : 0 < q.gap (inl d.a) (inl d.b) := by rw [← Tariff.pull_gap,e];exact d.long
  obtain ⟨k,u,r,t⟩ := a.slope b
  exact ⟨⟨⟨_,q,_,_,_,_,_,d.line.map e,b,a⟩,k,u,r,t,Tariff.mark _,h⟩⟩

end
end Ledger
