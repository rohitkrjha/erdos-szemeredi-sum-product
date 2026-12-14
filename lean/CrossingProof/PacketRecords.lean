import CrossingProof.SignedIdentity
import CrossingProof.JointError

/- Chapter 8. §8.6. Specialization to the compressed kit. The exponent is in the required range and the row cap is at most N times ℓ^(P+3). -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.First

variable {s : Scale} {A : Slab s.ports}
def library (u : Packet A) : Library s where
  D := u.D
  L := u.kit ()
  C := u.costGate

structure Narrow (B : Library s) : Prop where
  dim : Nat.card B.D ≤ s.B 1
  records : Nat.card B.L.R ≤ 2^(s.B 200)
  charge : ∀ r d, |B.L.charge r d| ≤ 2^(s.B 1)
  slope : ∀ d, |B.C.slope d| ≤ 1
  limit : ∀ d, |B.C.limit d| ≤ s.D

lemma narrow (u : Packet A) : Narrow (library u) :=
  ⟨u.dim,(u.tiny ()).records,(u.tiny ()).charge,u.slope,u.limit⟩

variable [s.Ample]
lemma feasible (u : Packet A) : (library u).Feasible := by
  intro x t a
  obtain ⟨le,lo,hi⟩ := u.bounds (fun _ : s.pid => ()) s.all_ports (s.words x t.1)
    _ (s.power_nonpos t.1) t.2 a
  refine ⟨le.trans ?_,lo,hi⟩
  rw [mul_assoc,← s.B_add]
  exact Nat.mul_le_mul_left _ (s.B_mono (by decide))

lemma approx {M R K : ℕ} (u : Packet A) (P : Annotation (library u) M R K)
    {F : Host s} (h : Handles A F) (x : s.Input) :
    Near (1/4) (F.val x) (P.soup.val x) := by
  rw [P.exact_sum (feasible u)]
  exact joint_error u h x

end SumProductProof.First

end

