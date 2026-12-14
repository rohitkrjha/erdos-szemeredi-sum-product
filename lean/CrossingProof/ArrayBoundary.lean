import CrossingProof.RowFlux
import CrossingProof.ArrayPorts

/- Chapter 8. §8.6. Flux vanishes at a fixed nonterminal half-edge. Only the chosen upper ports contribute to the exterior area. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.First

open Map
variable {n m b : ℕ}

def topPoint (h : b ≤ m+1) (i : Fin b) : Point n m := (0,Fin.castLE h i)
def rim (h : b ≤ m+1) : List (Dart (Point n m)) := List.ofFn fun i => (topPoint h i,0)

lemma rim_out (h : b ≤ m+1) (v : Point n m) {p : Port} (ne : p ≠ 0) :
    (v,p) ∉ rim h := by
  intro a
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp a
  exact ne (congrArg Prod.snd hi.symm)

lemma no_flux {h : b ≤ m+1} {u : Dart (Point n m) → Plane}
    (g : (network n m).Flow (rim h) u) (d) (off : d ∉ rim h) (free : across d = d) :
    u d = 0 := by
  have k := g.neg d off
  rw [network_flip,free] at k
  exact Prod.ext (neg_eq_self.mp (congrArg Prod.fst k.symm))
    (neg_eq_self.mp (congrArg Prod.snd k.symm))

lemma opposite {a : ℕ} (u : Fin a → Plane) :
    lineArea (fun i => -u i) = lineArea u := by
  have negSum (l : List Plane) : (l.map Neg.neg).sum = -l.sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih,add_comm]
  have neg (l : List Plane) : area (l.map Neg.neg) = area l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons,area_cons,area_cons,ih,negSum]
      simp [wedge]
  rw [lineArea,lineArea,← neg (List.ofFn u),List.map_ofFn]
  rfl

lemma trim_top {a : ℕ} (f : Fin a → Plane) (h : b ≤ a) (z : ∀ i, b ≤ i.val → f i = 0) :
    lineArea f = lineArea (fun i => f (Fin.castLE h i)) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  have empty (j : ℕ) : area (List.replicate j (0 : Plane)) = 0 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ,area_cons,ih]; simp [wedge]
  have tail : List.ofFn (fun i => f (Fin.natAdd b i)) = List.replicate r 0 := by
    refine List.eq_replicate_iff.mpr ⟨by simp,?_⟩
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact z _ (Nat.le_add_right ..)
  unfold lineArea
  rw [List.ofFn_add,tail,area_append,empty]
  simp [wedge]

end SumProductProof.First

end

