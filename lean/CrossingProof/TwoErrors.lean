import CrossingProof.Precision

/- Chapter 8. §8.2. Recover small integer coefficients from two opposite divisibility bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

variable {l h m b : ℕ} {x : ℤ} {mid lo hi : ℝ}

lemma residual (hx : |x| ≤ 2^b) (hm : b+2 ≤ m)
    (ma : Above (-(l:ℤ)) mid) (mb : Below ((h:ℤ)+b) mid)
    (el : Below (-(l:ℤ)+b) lo) (eh : Above h hi)
    (a : Almost (l+h) x (mid + lo + hi)) :
    ∃ u v : ℤ, |u| ≤ 2^m ∧ |v| ≤ 2^m ∧
      (x:ℝ) = mid + ((2:ℝ)^(-(l:ℤ))*u + (2:ℝ)^(h:ℤ)*v) := by
  obtain ⟨z,hz,small⟩ := a
  let high := hi+z
  let low := (x:ℝ)-mid-high
  have top : Above h high := eh.add (hz.mono (by omega))
  have bot : Above (-(l:ℤ)) low :=
    (((Above.int x).mono (by omega)).sub ma).sub (top.mono (by omega))
  have lv : Below (-(l:ℤ)+b+1) low := by
    convert el.add (small.mono (l := -(l:ℤ)+b) (by omega)) using 1
    dsimp [low,high]
    ring
  have hv : Below ((h:ℤ)+b+1+1) high := by
    have key := ((Below.int hx).mono (l := (h:ℤ)+b) (by omega)).sub mb
    rw [show high = (x:ℝ)-mid-low by dsimp [low];ring]
    exact key.sub (lv.mono (by omega))
  obtain ⟨u,hu,eu⟩ := bot.strip (n := m) (lv.mono (by omega))
  obtain ⟨v,hv,ev⟩ := top.strip (n := m) (hv.mono (by omega))
  refine ⟨u,v,hu,hv,?_⟩
  rw [← eu,← ev]
  unfold low
  ring

end SumProductProof.Patch

end

