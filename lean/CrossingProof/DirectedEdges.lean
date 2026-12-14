import CrossingProof.ManyWires

/- Chapter 8. §8.2. Use one orientation per nonloop edge. The two endpoint lists and the designated free ports are disjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

variable {V : Type} [Fintype V] {s : ℕ}
    (G : Map V) (pos : V → ℕ) (leg : Fin s → Dart V)

def forward := Finset.univ.filter fun d : Dart V => pos d.1 < pos (G.flip d).1
@[simp] lemma forward_iff {d : Dart V} :
    d ∈ forward G pos ↔ pos d.1 < pos (G.flip d).1 := by simp [forward]

lemma incidence (hp : Function.Injective pos) (hi : Function.Injective leg)
    (hf : ∀ i, G.flip (leg i) = leg i) (k : ℕ) :
    (∑ d ∈ forward G pos, (hit k (pos d.1) + hit k (pos (G.flip d).1))) +
      (∑ i, hit k (pos (leg i).1)) ≤ 4 := by
  let A := forward G pos
  let B := A.image G.flip
  let D := Finset.univ.image leg
  let f (d : Dart V) := hit k (pos d.1)
  have a (d) (hd : d ∈ A) : pos d.1 < pos (G.flip d).1 := (forward_iff ..).mp hd
  have b (d) (hd : d ∈ B) : pos (G.flip d).1 < pos d.1 := by
    obtain ⟨x,h,rfl⟩ := Finset.mem_image.mp hd
    rw [G.flip_flip]
    exact a x h
  have e : Disjoint A B := Finset.disjoint_left.mpr fun d ha hb => (a d ha).not_ge (b d hb).le
  have z : Disjoint (A ∪ B) D := by
    apply Finset.disjoint_left.mpr
    intro d hd hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    rcases Finset.mem_union.mp hd with h|h
    · simpa [hf] using a _ h
    simpa [hf] using b _ h
  have inj : Function.Injective (onDart pos) := by
    intro x y h
    exact Prod.ext (hp (congrArg Prod.fst h)) (congrArg (fun d : Dart ℕ => d.2) h)
  have bound := few_hits inj (A ∪ B ∪ D) k
  change ∑ d ∈ A ∪ B ∪ D, f d ≤ 4 at bound
  rw [Finset.sum_union z,Finset.sum_union e] at bound
  unfold B D at bound
  rw [Finset.sum_image G.involutive.injective.injOn,Finset.sum_image hi.injOn] at bound
  rw [Finset.sum_add_distrib]
  exact bound

lemma load_bound (hp : Function.Injective pos) (hs : ∀ v, s ≤ pos v) (hi : Function.Injective leg)
    (hf : ∀ i, G.flip (leg i) = leg i) (k : ℕ) :
    (∑ d ∈ forward G pos, (hit k (pos d.1) + hit k (pos (G.flip d).1))) +
      (∑ i : Fin s, (hit k (pos (leg i).1) + hit k i.val)) ≤ 4 := by
  rw [Finset.sum_add_distrib (s:=Finset.univ)]
  rcases lt_or_ge k s with h|h
  · have no (v : V) : hit k (pos v) = 0 := ite_eq_right (h.trans_le (hs v)).ne
    have inj : Function.Injective (fun i : Fin s => (i.val,(0:Port))) :=
      fun _ _ e => Fin.ext (congrArg Prod.fst e)
    simpa only [no,zero_add,Finset.sum_const_zero] using few_hits inj Finset.univ k
  have no (i : Fin s) : hit k i.val = 0 := ite_eq_right (i.isLt.trans_le h).ne'
  simpa only [no,Finset.sum_const_zero,add_zero] using incidence G pos leg hp hi hf k

end SumProductProof.Patch

end

