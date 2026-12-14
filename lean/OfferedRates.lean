import FoldedOffer

/- A scaled extension reads every tested split at the required rate. -/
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

omit [NormedSpace ℝ E] in
lemma fee_slack (l : Layout p T) (hj : 0 < j) :
    ((↑(l.H*j):ℝ)^2)*((p.cost T-7)/j) ≤ (j:ℝ)*(l.Rate-2) := by
  have h : (1:ℝ) ≤ l.H := by exact_mod_cast l.side.1
  unfold Rate
  rw [Nat.cast_mul,mul_pow,mul_assoc, sq (j:ℝ),mul_assoc, mul_div_cancel₀ _
    (by exact_mod_cast hj.ne' : (j:ℝ) ≠ 0)]
  linarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) h) (Nat.cast_nonneg j),
    Nat.cast_nonneg (α:=ℝ) j]

lemma near (hp : Least p) (hf : f.probes ⊆ l.d.tests) (hm : 0 < m) {s : ℝ} (hs : 0 < s)
    (h : l.Ready ((q.pull i).scale s hs.le))
    (e : s*(q.pull i) b.C + b.k*(s*(q.pull i) (just l.reserve ^ A) + l.Rate - 2)
        ≤ s*(q.pull i) b.Y) : Nonempty (Offer f b (l.a*m) i q) := by
  let j := l.a*m
  have hj : 0 < j := Nat.mul_pos l.groups.pos hm
  obtain ⟨z,hz,v⟩ := l.extend (w:=q.scale s hs.le) (i:=i) hp hm h
  refine ⟨⟨z,s,hs,hz,f.beta/j,div_nonneg f.paid (by positivity),
    (p.cost T-7)/j,fun x => f.read_of_probes (fun W hW => v.cost x W (hf hW))
      (by exact_mod_cast hj),?_⟩⟩
  have t := v.panels
  rw [recover,hz] at t
  change (z.pull (liftSite i)).tile (l.tether j) ≤ s*(q.pull i).tile l.reserve at t
  rw [Tariff.power] at e
  change s*(q.pull i) b.C + b.k*(s*(A*(q.pull i).tile l.reserve) + l.Rate - 2)
    ≤ s*(q.pull i) b.Y at e
  rw [Nat.cast_mul A]
  linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg j),
    mul_le_mul_of_nonneg_left (l.fee_slack hj) (Nat.cast_nonneg b.k),
    mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (b.k:ℝ)*A*j)]

theorem supply_offer (hp : Least p) (hf : f.probes ⊆ l.d.tests) (hm : 0 < m) (b : l.Choice A)
    (i : E → S) (q : Tariff S) : Nonempty (Offer f b (l.a*m) i q) := by
  rcases b.bounds (q.pull i) with ⟨_,h⟩|⟨_,hs,u,_,k⟩
  · exact far f _ h
  exact near hp hf hm hs u k

end
end Ledger.Smooth.Layout
