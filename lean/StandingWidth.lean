import MovingSites

/- Only the enlarged set of all temporary endpoints is charged
during the two residue sums. The reference position label is charged
on the four original sites. -/
set_option autoImplicit false
set_option maxHeartbeats 790000
namespace Ledger.Placement
noncomputable section
open Classical
open Real (log exp)

variable [F : Drawing] {g t : ℝ}

lemma front (ht : 0 ≤ t) : dist A (L t) ≤ 1 + t := by
  have h := dist_triangle A (L 0) (L t)
  rw [AL₀,L,L,vert,zero_sub,abs_neg,abs_of_nonneg ht] at h
  exact h

lemma back (hg : 1 ≤ g) (ht : 0 ≤ t) : dist (M t) (T g) ≤ g + t := by
  have h := dist_triangle (M t) (M 0) (T g)
  rw [MT₀ hg,M,M,vert,sub_zero,abs_of_nonneg ht,add_comm t] at h
  exact h

lemma upper (hg : 1 ≤ g) (ht : 0 ≤ t) : width (pads g t) ≤ dist A (T g) + 6*t := by
  have h1 := ready.attach (D:={L t,A}) (s:=L t) (by simp) (M t)
  have h2 := ready.attach (D:={M t,L t,A}) (s:=M t) (by simp) (T g)
  rw [ready.pair,dist_comm (L t) A,dist_comm (M t) (L t),LM] at h1
  rw [dist_comm (T g)] at h2
  have h3 := ready.attach (D:=sites g t) lmem (L 0)
  have h4 := ready.attach (D:=insert (L 0) (sites g t)) (s:=M t)
    (Finset.mem_insert_of_mem mmem) (M 0)
  have h5 := ready.attach (D:=insert (M 0) (insert (L 0) (sites g t))) (s:=M t)
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem mmem)) (M (2*t))
  have e : dist (L 0) (L t) = t := by rw [L,L,vert,zero_sub,abs_neg,abs_of_nonneg ht]
  have f : dist (M 0) (M t) = t := by rw [M,M,vert,zero_sub,abs_neg,abs_of_nonneg ht]
  have q : dist (M (2*t)) (M t) = t := by rw [M,M,vert,show 2*t-t=t by ring,abs_of_nonneg ht]
  rw [e] at h3
  rw [f] at h4
  rw [q] at h5
  change charges.width (insert (M t) (insert (L t) {A})) ≤ _ at h1
  unfold pads sites at *
  unfold width charges at *
  rw [AT hg]
  linarith only [h1,h2,h3,h4,h5,front ht,back hg ht,ht]

lemma cheap (ht : 0 ≤ t) (hs : t ≤ 1) : width (tri t) ≤ fee t ∧ fee t ≤ 3 := by
  have h := ready.attach (D:={M t,L t}) (s:=L t) (by simp) A
  rw [ready.pair,add_comm] at h
  exact ⟨h,by rw [fee,dist_comm (M t),LM]; linarith only [front ht,hs]⟩

structure Advantage (g t : ℝ) : Prop where
  pos : 0 < flare
  small : flare ≤ 10*t
  left : dist A (L t) + dist A (L (-t)) ≤ 2 + flare
  right : dist (M t) (T g) + dist (M (-t)) (T g) ≤ 2*g + flare/g
  saving : dist A (T g) + flare/20 ≤ width (sites g t)+width (tri t)-fee t

end
end Ledger.Placement
