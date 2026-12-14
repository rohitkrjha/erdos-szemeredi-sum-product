import CrossingProof.DiskArray

/- Chapter 8. §8.6. The exposed terminals occupy distinct boundary slots. Port zero of each is reserved for the wire to the outside. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.First

variable {n m b : ℕ}
def terminal (b : ℕ) (x : Point n m) : Option (Fin b) :=
  if p : x.1 = 0 ∧ x.2.val < b then some ⟨x.2,p.2⟩ else none

lemma terminal_at (h : b ≤ m+1) (v : Point n m) (i : Fin b) :
    terminal b v = some i ↔ v = topPoint h i := by
  unfold terminal
  constructor
  · split
    · rename_i a
      intro e
      cases Option.some.inj e
      exact Prod.ext a.1 rfl
    simp
  rintro rfl
  simp [topPoint]

lemma boundary_panel (h : b ≤ m+1) : (network n m).Panel (terminal b) where
  preconn := network_conn
  each i := ⟨topPoint h i,(terminal_at h _ i).mpr rfl,fun v e => (terminal_at h v i).mp e⟩
  stub := by
    rintro ⟨i,j⟩ e
    by_cases k : i = 0
    · subst i
      simp
    simp [terminal,k] at e
  disk_of r hr := by
    have : r = topPoint h := funext fun i => (terminal_at h _ _).mp (hr i)
    subst r
    exact disk_array h

end SumProductProof.First

end

