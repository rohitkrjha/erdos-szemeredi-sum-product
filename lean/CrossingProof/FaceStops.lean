import CrossingProof.CyclicValues

/- Chapter 8. §8.3. Starting at each corner, stop at the first mark. On a cycle without marks, stop at its unique minimum. This is the cut-face variant of the chapter's face labels. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Euler

open Function
structure Runs (D : Type) (M b : ℕ) where
  perm : Equiv.Perm D
  mark : D → Option (Fin b)
  key : D → Fin M
  inj : Injective key
  priority : ∀ x y, mark x ≠ none → mark y = none → key x ≤ key y

namespace Runs
open Function
variable {D : Type} {M b : ℕ} (r : Runs D M b)

include r in
lemma finite : Finite D := Finite.of_injective _ r.inj

def orbit (d : D) := Set.range (fun k => r.perm^[k] d)
lemma start (d) : d ∈ r.orbit d := ⟨0,rfl⟩
lemma onward {d e a} (h : e ∈ r.orbit d) (g : a ∈ r.orbit e) : a ∈ r.orbit d := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact ⟨j+i,iterate_add_apply ..⟩
lemma back (d) : d ∈ r.orbit (r.perm d) := by
  have := r.finite
  let X := r.orbit (r.perm d)
  have closed : Set.MapsTo r.perm X X := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i+1,iterate_succ_apply' ..⟩
  let f : X → X := fun e => ⟨r.perm e,closed e.property⟩
  have onto : Surjective f := Finite.surjective_of_injective fun _ _ e =>
    Subtype.ext (r.perm.injective (congrArg Subtype.val e))
  obtain ⟨y,hy⟩ := onto ⟨_,r.start (r.perm d)⟩
  have e : y.val = d := r.perm.injective (congrArg Subtype.val hy)
  exact (show d ∈ X from e ▸ y.property)

lemma rev {d e} (h : e ∈ r.orbit d) : d ∈ r.orbit e := by
  obtain ⟨i,rfl⟩ := h
  induction i with
  | zero => exact r.start d
  | succ i ih =>
    dsimp only
    rw [iterate_succ_apply']
    exact r.onward (r.back _) ih

def stop (d) := r.mark d ≠ none ∨
  ∀ e ∈ r.orbit d, r.mark e = none ∧ r.key d ≤ r.key e

lemma hit (d) : ∃ j, r.stop (r.perm^[j] d) := by
  have := r.finite
  by_cases h : ∃ e ∈ r.orbit d, r.mark e ≠ none
  · obtain ⟨e,⟨i,rfl⟩,u⟩ := h
    exact ⟨i,.inl u⟩
  push Not at h
  let _ := Fintype.ofFinite D
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image (r.orbit d).toFinset r.key
    ⟨d,Set.mem_toFinset.mpr (r.start d)⟩
  obtain ⟨i,rfl⟩ := Set.mem_toFinset.mp ha
  refine ⟨i,.inr fun e he => ?_⟩
  have q := r.onward (Set.mem_toFinset.mp ha) he
  exact ⟨h e q,hmin _ (Set.mem_toFinset.mpr q)⟩

def dist (d : D) := Nat.find (r.hit d)
def root (d : D) := r.perm^[r.dist d] d
lemma ends (d) : r.stop (r.root d) := Nat.find_spec (r.hit d)
lemma mem (d) : r.root d ∈ r.orbit d := ⟨r.dist d,rfl⟩
lemma zero (d) (h : r.stop d) : r.dist d = 0 :=
  Nat.eq_zero_of_le_zero (Nat.find_min' (r.hit d) (m:=0) h)
lemma fixed (d) (h : r.stop d) : r.root d = d := by rw [root,r.zero d h,iterate_zero_apply]
lemma root_stop (d) (h : r.mark d ≠ none) : r.root d = d := r.fixed d (.inl h)
lemma root_root (d) : r.root (r.root d) = r.root d := r.fixed _ (r.ends d)
end Runs

end SumProductProof.Map.Euler

end

