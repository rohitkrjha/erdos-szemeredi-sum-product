import ClearSizes

/- The real-place estimate needed for the marked products. Its
loss is independent of all heights and of the word length. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {X S : Type} [Fintype X] {e z : X → ℚ} {u h b : ℝ}
    {B : Board S X} {D : Finset S} {H : Book S}

def Book.extra (H : Book S) (D : Finset S) (u : ℝ) :=
  (2*H.toll D+1) * (32*(u+2)/u)

lemma Book.extra_ge (H : Book S) (D : Finset S) (hu : 0 < u) :
    H.toll D ≤ H.extra D u := by
  have hp : 1 ≤ 32*(u+2)/u := (le_div_iff₀ hu).mpr (by linarith)
  have ht := H.toll_nn D
  unfold extra
  exact le_trans (by linarith : H.toll D ≤ 2*H.toll D+1)
    (le_mul_of_one_le_right (by linarith) hp)

lemma Tested.real_lift (t : Tested H) (hs : D.Nonempty) (hl : B.supp ⊆ D)
    (hu : 0 < u) (hh : 8 ≤ u*h)
    (hc : (Fintype.card X:ℝ) ≤ exp (u*h/4))
    (hi : ∀ x, ∃ y : ℤ, (e+z) x = y)
    (he : ∀ i, |(e i:ℝ)| ≤ exp (-(u*h/2)))
    (hz : ∀ i, |(z i:ℝ)| ≤ exp ((u+2)*2*h))
    (hv : H.qval B z ≤ ↑b) :
    H.qval B e ≤ ↑(b+H.extra D u) := by
  obtain ⟨m,x,hx⟩ := clearable e
  obtain ⟨n,y,hy⟩ := clearable z
  have ha := hx.extra hy.1
  have hb := hy.extra hx.1
  rw [Nat.mul_comm n] at hb
  rw [H.of_clear _ ha]
  rw [H.of_clear _ hb] at hv
  have hh' : 0 < h := pos_of_mul_pos_right (by linarith : 0 < u*h) hu.le
  have hc' : (Fintype.card X:ℝ) ≤ exp (2*(u*h/8)) := hc.trans_eq (by ring_nf)
  refine t.small (θ:=u/(32*(u+2))) (d:=4*(u+2)*h)
    hs hl ha.1 (ha.integral hb hi) (ha.size he hc') ((hb.size hz hc').mono ?_)
    (by positivity) ?_ (H.extra_ge D hu) ?_ hv
  · nlinarith only [hh',hh]
  · rw [show u/(32*(u+2))*(4*(u+2)*h) = u*h/8 by field_simp;ring]
    linarith only [hh,Real.log_two_lt_d9]
  unfold Book.extra
  apply le_of_eq
  field_simp


end
end Ledger
