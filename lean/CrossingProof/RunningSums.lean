import CrossingProof.PostingOrder
import CrossingProof.RippleShift

/- Chapter 8. §8.5. At an address boundary reset the accumulator. Prove the bound for signed amounts by adding one position-width to the field length, including signs. -/
set_option autoImplicit false
set_option maxHeartbeats 1560000
noncomputable section
open Classical
namespace SumProductProof.Host.Cargo

open Codec
variable {s : Scale}

abbrev width (s : Scale) := s.L + ch s
abbrev bits (s : Scale) := width s + span s
abbrev Acc (s : Scale) := Signed (bits s)
abbrev Bundle (s : Scale) := Letter s × Acc s
abbrev accCodec (s : Scale) : Codec (Acc s) := signed _
abbrev bundleCodec (s : Scale) : Codec (Bundle s) := (letterCodec s).prod (accCodec s)

lemma bit_length (s : Scale) [s.Ample] : (accCodec s).len ≤ span s + 3*s.L := by
  rw [accCodec,len_signed,bits,width]
  have a := (ch_bound s).trans (s.B_mono (show 2 ≤ 10000 by decide))
  have b := s.T_lt_L
  have := s.T_pos
  change ch s ≤ s.L at a
  omega

def Cut (j : Pos (width s)) (a b : Letter s) := j.val = 0 ∨ a.addr ≠ b.addr
def Step (j : Pos (width s)) (a b : Bundle s) :=
  a.2.val = a.1.amt.val + (if Cut j a.1 b.1 then 0 else b.2.val) ∧
    (Cut j a.1 b.1 → b.2.val ≤ limit b.1.addr)

variable (v : Block (width s) (Letter s))

def running (i : Pos (width s)) : Acc s := ⟨∑ j, if j ≤ i then charge (v j) (v i).addr else 0,by
  refine (Int.natAbs_sum_le ..).trans ((Finset.sum_le_sum (g:=fun _ => 2^span s) ?_).trans ?_)
  · intro j _
    unfold charge postAt
    split_ifs
    · exact (v j).amt.property
    all_goals exact Nat.zero_le _
  · simp [Pos,bits,pow_add]⟩

lemma before {i j : Pos (width s)} (a : Monotone v)
    (cut : Cut i (v i) (v (prev i))) (h : j < i) : (v i).addr ≠ (v j).addr := by
  change j.val < i.val at h
  have p : i.val ≠ 0 := by omega
  have e : (prev i).val = i.val-1 := ite_eq_right p
  intro eq
  exact cut.resolve_left p (eq.trans (Letter.addr_middle
    (a (show j.val ≤ (prev i).val by omega)) (a (show (prev i).val ≤ i.val by omega)) eq.symm))

lemma prior (a : Monotone v) (i : Pos (width s)) :
    (∑ j, if j < i then charge (v j) (v i).addr else 0) =
      if Cut i (v i) (v (prev i)) then 0 else (running v (prev i)).val := by
  split
  · rename_i cut
    apply Finset.sum_eq_zero
    intro j _
    split
    · exact charge_zero _ (before v a cut ‹_›)
    rfl
  rename_i same
  have nonzero : i.val ≠ 0 := fun e => same (.inl e)
  have equal : (v i).addr = (v (prev i)).addr := not_not.mp fun e => same (.inr e)
  have p : (prev i).val = i.val-1 := ite_eq_right nonzero
  apply Finset.sum_congr rfl
  intro j _
  have e : j < i ↔ j ≤ prev i := show j.val < i.val ↔ j.val ≤ (prev i).val by omega
  simp only [e,equal]

lemma recurrence (a : Monotone v) (i : Pos (width s)) :
    (running v i).val = (v i).amt.val +
      (if Cut i (v i) (v (prev i)) then 0 else (running v (prev i)).val) := by
  rw [← prior v a]
  have h := Fintype.sum_ite_eq' i (fun _ => (v i).amt.val)
  rw [← h,← Finset.sum_add_distrib]
  dsimp only [running]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy j i with e|rfl|e
  · simp [e,e.le,e.ne]
  · simp
  · simp [e.ne',not_le.mpr e,not_lt.mpr e.le]

end SumProductProof.Host.Cargo

end

