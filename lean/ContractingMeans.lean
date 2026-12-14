import OmitSlots
import MeanIteration

/- Averaging all but the marked entry contracts the distance between different marks. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Average
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S I J R : Type} {p : Tariff S} {q : Tariff R} {n m : ℕ}
open Omit
variable [Fintype J] {r : Tariff (Family J S)} {d : ℝ}
  {z : Tariff (Fin n → Family J S)}
  (h : Average p J r d) (k : Fintype.card J = n+1)
  (a : Bary r (Fin n) z) (b : 2 ≤ n)

def drop (k : Fintype.card J = n+1) (x : Family J S) (i : Fin n) : Family J S :=
  (x.1,slot k x.2 i)

include h k a b

lemma shrink (x : J → S) (i j : J) :
    (z.pull (drop k)).gap (x,i) (x,j) ≤ (d/2) * p.gap (x i) (x j) := by
  let e := Equiv.swap i j
  have t := a.matched (drop k (x,i)) (drop k (x,j)) (reorder k i e)
  have l : e i = j := Equiv.swap_apply_left _ _
  have f (q : Fin n) : slot k j (reorder k i e q) = e (slot k i q) := by
    conv_lhs => arg 2;rw [← l]
    exact action k i e _
  simp only [drop,f] at t
  have u := (swaps k _ r (fun i => (x,i)) i j)
  rw [Tariff.pull_gap]
  have t' := t.trans u
  rw [r.gap_swap (x,j),Fintype.card_fin] at t'
  have l' := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ n by exact_mod_cast b)
    (z.gap_pos (drop k (x,i)) (drop k (x,j)))
  linarith only [l'.trans (t'.trans (h.diam x i j))]

lemma permutation (x : J → S) (e : Equiv.Perm J) (j : J) :
    (z.pull (drop k)).gap (x ∘ e,j) (x,e j) = 0 := by
  let : NeZero n := ⟨by omega⟩
  rw [Tariff.pull_gap]
  apply a.together (reorder k j e)
  intro i
  simp only [drop,action]
  exact h.perm .. 

lemma preserve (j : J) : (z.pull (drop k)).pull (col j ∘ fixed J) = p := by
  let : NeZero n := ⟨by omega⟩
  rw [Tariff.pull_twice,← h.keep j,← a.keep,Tariff.pull_twice]
  apply Tariff.pull_eq
  intro s
  apply a.together (Equiv.refl _)
  intro i
  exact h.constants ..


end
end Ledger.Average
