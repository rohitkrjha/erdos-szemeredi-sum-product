import LayerProbes

/- Budget for evaluating every local strand on the same extension. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Smooth.Layout
noncomputable section
open Classical
open Real (log exp)

open Menu
open scoped Pointwise
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E} {T : Pack E}
    {S : Type} {j m A : ℕ} {l : Layout p T} {q : Tariff S}
    {i : E → S} {f : Fork p T} {b : l.Choice A}

abbrev liftSite (i : E → S) : E ⊕ Grid → S ⊕ Grid := Sum.map i id

structure Offer (f : Fork p T) (b : l.Choice A) (j : ℕ) (i : E → S) (q : Tariff S) where
  z : Tariff (S ⊕ Grid)
  s : ℝ
  pos : 0 < s
  scale : z.pull Sum.inl = q.scale s pos.le
  μ : ℝ
  nn : 0 ≤ μ
  a : ℝ
  labels : ∀ x : l.Origins j, f.Reads
    ((z.pull (liftSite i)).pull (l.stamp (atGrid x))) a μ
  cover : b.k * ((((l.H*j:ℕ):ℝ)^2)*a +
    (A*j:ℕ) * (z.pull (liftSite i)).tile (l.tether j)) + j * (s * (q.pull i) b.C)
        ≤ j * (s * (q.pull i) b.Y)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma recover (z : Tariff (S ⊕ Grid)) (i : E → S) :
    (z.pull (liftSite i)).pull Sum.inl = (z.pull Sum.inl).pull i := by
  rw [Tariff.pull_twice,Tariff.pull_twice]
  rfl

lemma far (f : Fork p T) (j : ℕ)
    (h : (q.pull i) b.C + b.k * (q.pull i) (just l.loose ^ A) ≤ (q.pull i) b.Y) :
    Nonempty (Offer f b j i q) := by
  let z := q.pull (Sum.elim id (fun _ : Grid => i 0))
  have e : z.pull (liftSite i) = (q.pull i).pull (Sum.elim id (fun _ : Grid => 0)) := by
    unfold z
    rw [Tariff.pull_twice,Tariff.pull_twice]
    congr 1
    funext t
    cases t <;> rfl
  refine ⟨⟨z,1,one_pos,?_,0,le_rfl,0,?_,?_⟩⟩
  · unfold z
    rw [Tariff.pull_twice]
    apply Tariff.ext
    intro B
    change (q.pull id) B = 1*q B
    simp
  · intro x
    rw [e,Tariff.pull_twice]
    exact f.free (q.pull i) 0
  rw [e]
  rw [Tariff.power] at h
  push_cast
  have g := l.collapse_tether (q.pull i) j
  change (q.pull i) b.C + b.k * (A * (q.pull i).tile l.loose) ≤ _ at h
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg j),
    mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (b.k:ℝ)*A*j)]

end
end Ledger.Smooth.Layout
