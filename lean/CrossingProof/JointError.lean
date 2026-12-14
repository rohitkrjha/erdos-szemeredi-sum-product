import CrossingProof.Synchronized
import CrossingProof.IntegerCompression

/- Chapter 8. §8.6. Summation over all settings preserves a quarter-unit accuracy. Counting complete boundary words overcounts pairs harmlessly. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.First

open Grammar
variable {s : Scale} [s.Ample]

abbrev Packet (A : Slab s.ports) := Compression s z₁ 100 (fun _ : Unit => A)
variable {A : Slab s.ports}

def total (u : Packet A) (x : s.Input) : ℝ :=
  ∑ a : s.Setting, bundleValue (fun _ : s.pid => u.kit ()) u.costGate (s.words x a) (s.power a)

lemma joint_error (u : Packet A) {F : Host s} (h : Handles A F) (x : s.Input) :
    Near (1/4) (F.val x) (total u x) := by
  rw [s.evaluate_settings h x,total, show (1/4:ℝ) = err 2 by norm_num [err]]
  apply Near.sum_budget (fun a _ => u.near (fun _ : s.pid => ()) s.all_ports _ _ (s.power_nonpos a))
    (by rw [Finset.card_univ]; exact s.settings x)
  have h2 : 2 ≤ s.N*s.B z₁ :=
    (s.two_B.trans (s.B_mono (by decide : 1 ≤ z₁))).trans (Nat.le_mul_of_pos_left _ s.N_pos)
  exact (Nat.add_le_add_left h2 _).trans
    ((mul_two _).symm.le.trans (Nat.mul_le_mul_left _ s.two_B))

end SumProductProof.First

end

