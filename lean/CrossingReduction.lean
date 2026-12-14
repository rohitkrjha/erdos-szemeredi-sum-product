import NetworkReading

/- An approximate menu simulation would resolve the crossing at every prescribed precision. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Square
noncomputable section
open Classical
open Real (log exp)

open Dyad Menu Filter
open scoped Pointwise
variable {X Y Z K : Type} {w u v m n i j c b : ℕ}

theorem crossing (h : ¬ NonTree) : Crossing := by
  intro a d hd
  obtain ⟨ε,hε,le⟩ := rate d hd
  obtain ⟨D,e,b,r⟩ := offered h ε hε (a+1)
  obtain ⟨c,hc⟩ := network e
  obtain ⟨k,hk⟩ := e.output_bound
  let N := a + 3 + c + k + b
  refine ⟨N+N+c,?_⟩
  filter_upwards [r,le,eventually_gt_atTop 0] with w g l hw
  obtain ⟨I,i,u,f,j,m,s,t⟩ := g
  have j' := j.trans l
  have u₀ : (Fintype.card I:ℝ) ≤ box w := j'.trans (Dyad.mono (Nat.div_le_self ..))
  have j₀ : Fintype.card I ≤ 2 ^ (w/d) := by unfold box at j';exact_mod_cast j'
  have bound : a*w+1+w+c*w+k*w+b*w+1 ≤ N*w := by
    unfold N
    simp only [Nat.add_mul]
    omega
  have ex (i : I) : ∃ x : Term w, x.small (N*w+N*w+c*w) ∧
      ∀ z : Duo w, Close (a*w+1+w) (u i*(f i z:ℝ)) (x.read z) :=
    reading (w := w) (f := f i) (hc (s i)) (hk (s i)) (m i).1 bound
  choose T small eT using ex
  refine ⟨I,i,T,j₀,fun i => by rw [Nat.add_mul,Nat.add_mul];exact small i,?_⟩
  intro z
  rw [demand_eq]
  have h₀ := sum_bound (x:=fun i => u i*(f i z:ℝ)) (y:=fun i => (T i).read z) u₀
    (fun i => eT i z)
  have h₁ : a*w+1 ≤ (a+1)*w := by rw [Nat.add_mul,one_mul];omega
  exact merge le_rfl ((t z).mono h₁) h₀

theorem non_tree (h : ¬ Crossing) : NonTree := by
  by_contra g
  exact h (crossing g)


end
end Ledger.Square
