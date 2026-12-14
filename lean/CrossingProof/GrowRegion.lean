import CrossingProof.TreeCurrent

/- Chapter 8. §8.3. Adding a vertex by a tree edge splices its cyclic word into the previous boundary. The two missing entries cancel. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Route

variable {V : Type} {G : Map V}

variable {s : Finset V} {A : Endo V} {d e : Dart V} {l k : List (Dart V)}

lemma Region.grow (h : Region G s (d::l) A) (u : Region G {e.1} (e::k) .id)
    (edge : G.flip d = e) (out : e.1 ∉ s) :
    Region G (insert e.1 s) (l++k) (A.comp (wire d e l)) := by
  have inside := h.inside d (by simp)
  have ne : e ≠ d := by rintro rfl;contradiction
  have back : G.flip e = d := by rw [← edge,flip_flip]
  obtain ⟨dl,nl⟩ := List.nodup_cons.mp h.nodup
  obtain ⟨ek,nk⟩ := List.nodup_cons.mp u.nodup
  have left a (ha : a ∈ l) := h.inside a (List.mem_cons_of_mem _ ha)
  have right a (ha : a ∈ k) : a.1 = e.1 :=
    Finset.mem_singleton.mp (u.inside a (List.mem_cons_of_mem _ ha))
  have off a (ha : a ∈ k) : a.1 ∉ s := by rwa [right a ha]
  let B := wire d e l
  let C := A.comp B
  have bl x a (ha : a ∈ l) : B x a = x a :=
    wire_skip (by rintro rfl;contradiction) (by rintro rfl;exact out (left _ ha)) x
  have ck x a (ha : a ∈ k) : C x a = x a := by
    refine (h.agree (B x) a (.inl (off _ ha))).trans (wire_skip ?_ ?_ x)
    · rintro rfl;exact off _ ha inside
    rintro rfl;contradiction
  have sb x : ((d::l).map (B x)).sum = 0 := by
    rw [List.map_cons,List.sum_cons,List.map_congr_left (bl x)]
    simp [B,wire]
  have sc x (hx : ((l++k).map x).sum = 0) : ((e::k).map (C x)).sum = 0 := by
    have head : C x e = (l.map x).sum :=
      (h.agree (B x) e (.inl out)).trans (by simp [B,wire,ne])
    rw [List.map_cons,List.sum_cons,head,List.map_congr_left (ck x)]
    rwa [List.map_append,List.sum_append] at hx
  constructor
  · exact List.nodup_append.mpr ⟨nl,nk,fun a ha b hb eq => off a (eq ▸ hb) (left a ha)⟩
  · intro a ha
    rcases List.mem_append.mp ha with hl|hr
    · exact Finset.mem_insert_of_mem (left a hl)
    exact Finset.mem_insert.mpr (.inl (right a hr))
  · intro a ha miss
    by_cases ad : a = d
    · rw [ad,edge];exact ⟨Finset.mem_insert_self ..,ne⟩
    by_cases ae : a = e
    · rw [ae,back];exact ⟨Finset.mem_insert_of_mem inside,ne.symm⟩
    simp only [List.mem_append,not_or] at miss
    rcases Finset.mem_insert.mp ha with z|z
    · obtain ⟨i,j⟩ := u.used a (Finset.mem_singleton.mpr z) (by simp [ae,miss.2])
      exact ⟨Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp i)),j⟩
    obtain ⟨i,j⟩ := h.used a z (by simp [ad,miss.1])
    exact ⟨Finset.mem_insert_of_mem i,j⟩
  · rintro x a (ha|ha)
    · simp only [Finset.mem_insert,not_or] at ha
      exact (h.agree (B x) a (.inl ha.2)).trans
        (wire_skip (by rintro rfl;exact ha.2 inside) (by rintro rfl;exact ha.1 rfl) x)
    rcases List.mem_append.mp ha with hl|hr
    · exact (h.agree (B x) a (.inr (by simp [hl]))).trans (bl x a hl)
    exact ck _ _ hr
  · exact fun x a gx => h.skew (B x) a (wire_skew edge ne x a gx)
  · intro x hx v hv
    rcases Finset.mem_insert.mp hv with rfl|z
    · exact u.balance _ (sc x hx) _ (Finset.mem_singleton_self _)
    exact h.balance _ (sb x) v z
  intro x y hx hy
  have g := h.formula _ _ (sb x) (sb y)
  have j := u.formula _ _ (sc x hx) (sc y hy)
  rw [area_tail (sb x) (sb y) (bl x) (bl y)] at g
  rw [Finset.sum_singleton,area_tail (sc x hx) (sc y hy) (ck x) (ck y)] at j
  rw [Finset.sum_insert out,add_comm,List.map_append,area_append_closed]
  · exact congrArg₂ _ g j
  rw [← List.sum_append,← List.map_append,list_sum_pair,hx,hy]
  rfl

end SumProductProof.Map.Route

end

