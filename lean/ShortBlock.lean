import TraceBlock

/- Chapter 7. A leftover letter uses only its original integral map. All loss from that map is accounted for separately, with no exceptional-length requirement. -/
set_option autoImplicit false
set_option maxHeartbeats 1930000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable [Fintype X] {f : X → ℤ} {V : Pack S} {K B δ : ℝ} {m : ℕ}

lemma Block.short (M : Block g C w n l K P f V) (hw : 0 < w) (d : ℕ) (B : ℝ)
    (hr : 0 ≤ r) (hj : Terms M.L.J r) :
    ∃ H, Rated H C (tax g) ∧ ∃ b,
      Model H d w g.γ K B n (Tile.make V) b r (K*n) := by
  let _ := Fintype.ofFinite V.X
  have h0 (y) : |act f M.raw y| ≤ exp (K*n - B*(0:ℕ)) := by
    simpa using M.exact_size y
  have hs : M.L.Est M.raw (saving w n + K*(0:ℕ) + K*n) :=
    (M.crude hw).raise (by push_cast;linarith)
  obtain ⟨H,hH,b,q⟩ := M.L.branch (Q:=V.B) (p:=0) (K:=K) (B:=B) (t:=K*n)
    M.positive M.even hj (RingMap.const d (intMap M.v M.D)) h0
    (fun _ => hs) (fun _ => ⟨1,by simpa using Real.one_le_exp hr,Kernels.orig M.loc M.D⟩)
  refine ⟨H,hH,b,V,rfl,M.c,M.cBound,Unit,inferInstance,fun _ => 0,
    fun _ _ => act f M.raw,Terms.unit hr,fun _ => q,fun y => ?_⟩
  rw [Fintype.sum_unique]
  exact M.eq y

end Ledger.Lift

end

