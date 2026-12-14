import CrossingProof.Bits

/- Chapter 8. §8.2. Propagate an integer multiple and an absolute tolerance together. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

def Almost (p : ℕ) (x y : ℝ) : Prop :=
  ∃ z, Above p z ∧ Below (-(p:ℤ)) (x-y-z)

namespace Almost

variable {m n j : ℕ} {x y z : ℝ}

lemma refl (n x) : Almost n x x := ⟨0, Above.zero _, by simpa using Below.zero (-(n:ℤ))⟩

lemma mono (h : Almost m x y) (e : n ≤ m) : Almost n x y := by
  obtain ⟨a,ha,ea⟩ := h
  exact ⟨a,ha.mono (by omega),ea.mono (by omega)⟩

lemma trans (a : Almost (n+1) x y) (b : Almost (n+1) y z) : Almost n x z := by
  obtain ⟨s,hs,es⟩ := a
  obtain ⟨t,ht,et⟩ := b
  refine ⟨s+t,(hs.add ht).mono (by omega),?_⟩
  convert (es.add et).mono (l := -(n:ℤ)) (by omega) using 1
  ring

lemma scale (h : Almost m x y) (lo : Above (-(j:ℤ)) z) (hi : Below j z)
    (e : j+n ≤ m) : Almost n (z*x) (z*y) := by
  obtain ⟨s,hs,es⟩ := h
  refine ⟨z*s,(lo.mul hs).mono (by omega),?_⟩
  simpa only [mul_sub] using (hi.mul es).mono (l := -(n:ℤ)) (by omega)

lemma sum {I : Type} [Fintype I] {f g : I → ℝ}
    (a : Fintype.card I ≤ 2^j) (h : ∀ i, Almost (j+n) (f i) (g i)) :
    Almost n (∑ i, f i) (∑ i, g i) := by
  choose z hz ez using h
  refine ⟨∑ i, z i,(Above.sum hz).mono (by omega),?_⟩
  simpa only [Finset.sum_sub_distrib] using
    (Below.sum ez a).mono (l := -(n:ℤ)) (by omega)

end Almost

end SumProductProof.Patch

end

