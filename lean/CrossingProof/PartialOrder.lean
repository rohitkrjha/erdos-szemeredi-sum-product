import CrossingProof.ClosedWords

/- Chapter 8. §8.3. Splice the cyclic words at vertices along a growing spanning tree. Unused darts are still on the boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Route

variable {V : Type} {G : Map V}

abbrev Endo (V : Type) := (Dart V → ℚ) →ₗ[ℚ] (Dart V → ℚ)

structure Region (G : Map V) (s : Finset V) (l : List (Dart V)) (A : Endo V) : Prop where
  nodup : l.Nodup
  inside : ∀ d ∈ l, d.1 ∈ s
  used : ∀ d : Dart V, d.1 ∈ s → d ∉ l → (G.flip d).1 ∈ s ∧ G.flip d ≠ d
  agree : ∀ x (d : Dart V), d.1 ∉ s ∨ d ∈ l → A x d = x d
  skew : ∀ x d, x (G.flip d) = -x d → A x (G.flip d) = -A x d
  balance : ∀ x, (l.map x).sum = 0 → ∀ v ∈ s, ∑ i, A x (v,i) = 0
  formula : ∀ x y, (l.map x).sum = 0 → (l.map y).sum = 0 →
    ∑ v ∈ s, vertexArea (pair (A x) (A y)) v = area (l.map (pair x y))

lemma empty (G : Map V) : Region G ∅ [] .id :=
  ⟨by simp,by simp,by simp,fun _ _ _ => rfl,fun _ _ h => h,by simp,by simp [area]⟩

lemma start (G : Map V) (v : V) : Region G {v} (List.ofFn fun i => (v,i)) .id := by
  refine ⟨List.nodup_ofFn.mpr (fun _ _ => congrArg Prod.snd),?_,?_,
    fun _ _ _ => rfl,fun _ _ h => h,?_,?_⟩
  · intro d h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact Finset.mem_singleton_self _
  · rintro ⟨x,i⟩ hx ne
    have : x = v := Finset.mem_singleton.mp hx
    exact (ne (List.mem_ofFn.mpr ⟨i,by rw [this]⟩)).elim
  · intro x h u hu
    rw [List.map_ofFn,List.sum_ofFn] at h
    rw [Finset.mem_singleton.mp hu]
    exact h
  intro x y _ _
  rw [Finset.sum_singleton]
  rfl

variable {s : Finset V} {l r : List (Dart V)} {A : Endo V}

lemma Region.rotate (a : Region G s (l++r) A) : Region G s (r++l) A := by
  have p : (l++r).Perm (r++l) := List.perm_append_comm
  have eq (x : Dart V → ℚ) := (p.map x).sum_eq
  refine ⟨p.nodup a.nodup,fun d h => a.inside d (p.mem_iff.mpr h),
    fun d h q => a.used d h (mt p.mem_iff.mp q),
    fun x d h => a.agree x d (h.imp_right p.mem_iff.mpr),a.skew,
    fun x h => a.balance x ((eq x).trans h),?_⟩
  intro x y hx hy
  rw [a.formula x y ((eq x).trans hx) ((eq y).trans hy),List.map_append,List.map_append]
  symm
  apply area_cycle
  rw [← List.sum_append,← List.map_append,list_sum_pair,hx,hy]
  rfl

lemma Region.first (a : Region G s l A) (d : Dart V) (u : d.1 ∈ s)
    (w : (G.flip d).1 ∉ s) : ∃ t, Region G s (d::t) A := by
  obtain ⟨i,j,rfl⟩ := List.append_of_mem (show d ∈ l from by
    by_contra h
    exact w (a.used _ u h).1)
  exact ⟨_,a.rotate⟩

end SumProductProof.Map.Route

end

