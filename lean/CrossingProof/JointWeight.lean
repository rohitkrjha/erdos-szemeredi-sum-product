import CrossingProof.Tariffs
import CrossingProof.PartitionLayer
import CrossingProof.Clipping

/- Chapter 8. §8.4. Sum over all compatible exterior messages after the clipping estimate. The tests depend only on structural data, so they are constant through this inner sum. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params

open CutDeck
variable (p : Params)
variable {D I : Type} [Fintype I] {N S w : ℕ} {G : CostGate D} {j : ℤ}

lemma joint_value [DecidableEq I] {Y : Type} [Fintype Y]
    {J : I → Type} [∀ i, Fintype (J i)]
    (q : I → D → ℤ) (m : I → ℕ) (e : (i : I) → J i → ℤ)
    (x : Y → I → ℤ) (v : Y → (i : I) → J i → ℤ)
    (hw : 0 < w) (hg : GateOK G S) (ha : G.Accept j (∑ i, q i))
    (hm : ∑ i, m i ≤ N) (hc : Fintype.card I ≤ N)
    (hy : Fintype.card Y ≤ 2^(2 * p.bits w * N))
    (hj : ∀ i, Fintype.card (J i) ≤ 2^(p.C * patchBits w))
    (hx : ∀ y i, |x y i| ≤ 2^(p.C * patchBits w))
    (hv : ∀ y i z, |v y i z| ≤ 2^(p.C * patchBits w))
    (hex : ∀ y i, (x y i : ℝ) = ∑ z, (2:ℝ) ^ e i z * v y i z) :
    Near (err (4 * patchBits w * N))
      (G.coeff j (∑ i, q i) * ((∑ y, ∏ i, x y i : ℤ) : ℝ))
      (∑ z : ∀ i, J i, (p.gate w N G).coeff j (∑ i, p.tariff w G (q i) (m i) (e i (z i))) *
        ((∑ y, ∏ i, v y i (z i) : ℤ) : ℝ)) := by
  have budget : 2 * p.bits w * N + 4 * patchBits w * N ≤ p.C * patchBits w * N := by
    unfold C bits
    ring_nf
    omega
  simp_rw [Int.cast_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Near.sum_budget ?_ (by simpa using hy) budget
  intro y _
  have step := clip_prod p.B p.C p.L (patchBits w) N _ e (v y)
    (fun i => (x y i : ℝ)) p.bpos (Nat.mul_pos (by decide) hw) p.largeL (hg.nonpos ha)
    hc hj (fun i => by exact_mod_cast hx y i) (hv y) (hex y)
  rw [Finset.sum_filter] at step
  simp only [CostGate.coeff,accept_sum,exponent_sum,ha,hm,true_and,↓reduceIte,ite_mul,zero_mul]
  rw [Int.cast_prod]
  exact step

end SumProductProof.Grammar.Params

end

