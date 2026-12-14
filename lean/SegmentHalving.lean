import AdjoinFamily

/- An approximate segment is allowed a one-sided slack. Halving the parameter interval halves the slack, including for a pair straddling the midpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
variable {S R T : Type} {ι : Type*} {F : Filter ι} {q : ι → Tariff S} {p : Tariff S}

open Sum
variable {I : Type}

variable {a b x y : S} {v w : ℝ → S} {ε t s : ℝ}

structure Track (p : Tariff S) (a b : S) (v : ℝ → S) (ε : ℝ) : Prop where
  bounded (t : ℝ) : p.gap a (v t) ≤ p.gap a b
  left (t : ℝ) : 0 ≤ t → t ≤ 1 → p.gap a (v t) ≤ t * p.gap a b
  right (t : ℝ) : 0 ≤ t → t ≤ 1 → p.gap (v t) b ≤ (1-t+ε) * p.gap a b
  along (t s : ℝ) : 0 ≤ t → t ≤ s → s ≤ 1 →
    p.gap (v t) (v s) ≤ (s-t+ε) * p.gap a b

abbrev Arc (p : Tariff S) (a b : S) (v : ℝ → S) := Track p a b v 0

namespace Track

lemma start (p : Tariff S) (a b : S) : Track p a b (fun _ => a) 1 where
  bounded _ := by simpa using p.gap_pos a b
  left t h _ := by simpa using mul_nonneg h (p.gap_pos a b)
  right t _ h := le_mul_of_one_le_left (p.gap_pos a b) (by linarith)
  along t s _ h _ := by simpa using mul_nonneg (by linarith : 0 ≤ s-t+1) (p.gap_pos a b)

lemma map {r : Tariff R} {f : S → R} (h : Track p a b v ε) (he : r.pull f = p) :
    Track r (f a) (f b) (f ∘ v) ε := by
  subst p
  exact ⟨by simpa [Tariff.pull_gap] using h.bounded,by simpa [Tariff.pull_gap] using h.left,by simpa [Tariff.pull_gap] using h.right,by simpa [Tariff.pull_gap] using h.along⟩

lemma pull {f : R → S} {x y : R} {w : ℝ → R}
    (h : Track p (f x) (f y) (f ∘ w) ε) : Track (p.pull f) x y w ε :=
  ⟨by simpa [Tariff.pull_gap] using h.bounded,by simpa [Tariff.pull_gap] using h.left,
    by simpa [Tariff.pull_gap] using h.right,by simpa [Tariff.pull_gap] using h.along⟩

lemma halve (h : Track p a b v ε)
    (l : ∀ t : ℝ, t ≤ 1/2 → p.Mid a (v (2*t)) (w t))
    (r : ∀ t : ℝ, 1/2 < t → p.Mid (v (2*t-1)) b (w t)) : Track p a b w (ε/2) := by
  have z := p.gap_pos a b
  refine ⟨fun t => ?_,fun t ht hs => ?_,fun t ht hs => ?_,fun t s ht hts hs => ?_⟩
  · rcases le_or_gt t (1/2) with k|k
    · linarith only [(l t k).1,h.bounded (2*t),z]
    linarith only [(p.same_mid a).joint (r t k),h.bounded (2*t-1)]
  · rcases le_or_gt t (1/2) with k|k
    · linarith only [(l t k).1,h.left (2*t) (by linarith) (by linarith)]
    linarith only [(p.same_mid a).joint (r t k),h.left (2*t-1) (by linarith) (by linarith)]
  · rcases le_or_gt t (1/2) with k|k
    · linarith only [(l t k).joint (p.same_mid b),h.right (2*t) (by linarith) (by linarith)]
    linarith only [(r t k).2,h.right (2*t-1) (by linarith) (by linarith)]
  rcases le_or_gt s (1/2) with k|k
  · linarith only [(l t (hts.trans k)).joint (l s k),p.gap_self a,
      h.along (2*t) (2*s) (by linarith) (by linarith) (by linarith)]
  rcases le_or_gt t (1/2) with j|j
  · linarith only [(l t j).joint (r s k),h.right (2*t) (by linarith) (by linarith),
      h.left (2*s-1) (by linarith) (by linarith)]
  linarith only [(r t j).joint (r s k),p.gap_self b,
      h.along (2*t-1) (2*s-1) (by linarith) (by linarith) (by linarith)]

end Track

end
end Ledger
