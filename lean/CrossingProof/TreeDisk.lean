import CrossingProof.ExposedPorts

/- Chapter 8. §8.2. The bridge connects both networks. The two endpoint vectors cancel, so their areas add. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch.Network.Joint

variable {V W : Type} {A : Network V} {B : Network W} {l r : List (Dart V)}
    {p : Dart V} {q : Dart W} {t : List (Dart W)} (j : Joint A B l p r q t)

lemma reachL (x y : V) : j.graft.graph.Reach (Sum.inl x) (Sum.inl y) := by
  apply (j.a.preconn x y).map
  intro d
  by_cases h : d = p
  · rw [h,j.a.stub _ (by simp)]
  have t := j.graft.graph.reach_flip (left d)
  rw [j.flip_left,ite_eq_right h] at t
  exact t

lemma reachR (x y : W) : j.graft.graph.Reach (Sum.inr x) (Sum.inr y) := by
  apply (j.b.preconn x y).map
  intro d
  by_cases h : d = q
  · rw [h,j.b.stub _ (by simp)]
  have t := j.graft.graph.reach_flip (right d)
  rw [j.flip_right,ite_eq_right h] at t
  exact t

lemma preconn : j.graft.graph.Preconn := by
  have k := j.graft.graph.reach_flip (left p)
  rw [j.flip_left,ite_eq_left rfl] at k
  have h : ∀ x, j.graft.graph.Reach (Sum.inl p.1) x := by
    rintro (v|v)
    · exact j.reachL _ v
    exact k.trans (j.reachR _ v)
  exact fun a b => (h a).symm.trans (h b)

lemma disk [Finite V] [Finite W] : j.graft.graph.Disk j.legs := by
  intro u h
  obtain ⟨ha,hb,e⟩ := (j.compatible u neg_neg).mp h.neg
  have a : A.graph.Flow (l++p::r) (u ∘ left) := ⟨fun v => h.sum (.inl v),ha⟩
  have b : B.graph.Flow (q::t) (u ∘ right) := ⟨fun v => h.sum (.inr v),hb⟩
  have s := b.boundary_sum j.b.nodup j.b.stub
  have m : Map.totalArea u = Map.totalArea (u ∘ left) + Map.totalArea (u ∘ right) := by
    let _ := Fintype.ofFinite V
    let _ := Fintype.ofFinite W
    simp only [Map.totalArea_eq,Fintype.sum_sum_type]
    rfl
  rw [m,j.a.disk _ a,j.b.disk _ b]
  simp only [List.map_cons,List.map_map,List.map_append,legs]
  exact Map.area_insert _ _ _ e s

lemma good [Finite V] [Finite W] : j.graft.Good j.legs :=
  ⟨j.nodup,j.stub,j.disk,j.tree,j.preconn⟩

end SumProductProof.Patch.Network.Joint

end

