import PhysicalPositions

/- Costs and distances near a finite set of reference anchors. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Smooth.Net
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}
variable {d : Net p T} {q : Tariff E} {R : ℝ} {a : ℕ}
variable {S : Type} {w : Tariff S} {i : E → S} {g : Grid → S} {b : Grid → E} {L : Finset E}

lemma gap_change (w : Tariff S) (x y u v : S) :
    |w.gap x y - w.gap u v| ≤ w.gap x u + w.gap y v := by
  apply abs_le.mpr
  constructor
  · linarith only [w.gap_triangle u x v,w.gap_triangle x y v,w.gap_swap x u]
  linarith only [w.gap_triangle x u y,w.gap_triangle u v y,w.gap_swap y v]

structure Safe (d : Net p T) (ε : ℝ) : Prop where
  pos : 0 < ε
  dist : 5 * ε ≤ 1
  cost : (2 * d.M + 1) * ε ≤ d.δ/2

lemma safe (d : Net p T) : ∃ ε, d.Safe ε := by
  obtain ⟨ε,u,_,b⟩ := small (2*d.M+1) _ (half_pos d.pos)
  have := d.positive
  refine ⟨min ε (1/5),by positivity,?_,?_⟩
  · linarith only [min_le_right ε (1/5)]
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans b

structure Stable (d : Net p T) (q : Tariff E) (L : Finset E) (a : ℕ) (ε : ℝ) : Prop where
  pairs : ∀ x ∈ L, ∀ y ∈ L, (a:ℝ) * |q.gap x y - p.gap x y| ≤ ε
  fees : ∀ W ∈ d.tests, ∀ f : E → E, (∀ x ∈ W.rangeSet, f x ∈ L) →
    (a:ℝ) * (q.pull f).cost W ≤ (a:ℝ) * (p.pull f).cost W + ε

lemma stable (d : Net p T) (hL : L.Nonempty) (h : 0 < ε) (ha : 0 < a) :
    ∀ᶠ q in around p, d.Stable q L a ε := by
  have c : (0:ℝ) < a := by positivity
  have u := div_pos h c
  have k : ∀ᶠ q in around p, ∀ W ∈ d.tests, ∀ f : E → E, (∀ x ∈ W.rangeSet, f x ∈ L) →
      (q.pull f).cost W ≤ (p.pull f).cost W + ε/a :=
    (eventually_all_finset _).mpr fun W _ => around_cost p L hL W u
  filter_upwards [around_gap p L u,k] with q e g
  refine ⟨fun x hx y hy => (le_div_iff₀' c).mp (e x hx y hy),?_⟩
  intro W hW f hf
  have b := mul_le_mul_of_nonneg_left (g _ hW f hf) c.le
  rwa [mul_add,mul_div_cancel₀ _ c.ne'] at b

variable [NormedSpace ℝ E]
structure Placed (d : Net p T) (w : Tariff S) (i : E → S) (g : Grid → S) (b : Grid → E)
    (L : Finset E) (m a : ℕ) (ε R : ℝ) : Prop where
  stable : d.Stable (w.pull i) L a ε
  anchors : ∀ x, size x ≤ R → b x ∈ L
  error : ∀ x, size x ≤ R → (a:ℝ)*dist (b x) (d.loc (a*m) x) ≤ ε
  moves : ∀ x, size x ≤ R → (a:ℝ)*w.gap (g x) (i (b x)) ≤ ε


end
end Ledger.Smooth.Net
