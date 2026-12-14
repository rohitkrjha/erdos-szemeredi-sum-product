import CrossingProof.CompileChecks
import CrossingProof.Greedy

/- Chapter 8. §8.3. Store the size and degree of each candidate to compare their actual priorities. An additional count checks each reported pair against the neighbor's data. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator.Round

open Finset
variable {M : ℕ}

abbrev Data (M : ℕ) := Fin (M+1) × Fin (4*M+1)
abbrev Header (M : ℕ) := Fin M × Data M × (Trial → Fin M) × (Trial → Data M)
def own (a : Header M) := a.2.1
def targetsOf (a : Header M) := a.2.2.1
def copies (a : Header M) := a.2.2.2
def priority (Q : ℕ) (z : Data M) := Q*z.2.val + z.1.val
def loadOf (Q : ℕ) (a : Header M) := priority Q (own a)

abbrev DartStat := Option (Trial ⊕ Trial ⊕ Trial ⊕ Trial)
abbrev Stat := Option DartStat

abbrev less (k : Trial) : DartStat := some (.inl k)
abbrev mass (k : Trial) : DartStat := some (.inr (.inl k))
abbrev agree (k : Trial) : DartStat := some (.inr (.inr (.inl k)))
abbrev eligible (k : Trial) : DartStat := some (.inr (.inr (.inr k)))

def counts (Q : ℕ) (i : Fin M) (a : Header M) (j : Fin M) (b : Header M) : DartStat → Prop
  | none => True
  | some (.inl k) => j < targetsOf a k
  | some (.inr (.inl k)) => j = targetsOf a k
  | some (.inr (.inr (.inl k))) => j = targetsOf a k ∧ copies a k = own b
  | some (.inr (.inr (.inr k))) => j = targetsOf a k ∧
      Before j i (loadOf Q b) (loadOf Q a) ∧ b.1 = j

def weight (Q : ℕ) (e : Env (Fin M × Header M)) : Stat → ℕ
  | none => 1
  | some s => ∑ t : Port, if e.self.1 ≠ (e.nbr t).1.1 ∧
      counts Q e.self.1 e.self.2 (e.nbr t).1.1 (e.nbr t).1.2 s then 1 else 0

def CopyCheck (a : Header M) (k : Trial) (d n : ℕ) :=
  (d = 0 → copies a k = own a) ∧ (d ≠ 0 → 0 < n)

def Check (Q : ℕ) (i : Fin M) (a : Header M) (z : Stat → ℕ) :=
  (own a).1.val = z none ∧ (own a).2.val = z (some none) ∧
  (∀ k, Hit i k (own a).2.val (targetsOf a k) (z (some (less k))) (z (some (mass k)))) ∧
  (∀ k, CopyCheck a k (own a).2.val (z (some (agree k)))) ∧
  Pick i (targetsOf a) (priority Q ∘ copies a)
    (fun k => Heavy Q (loadOf Q a) (z (some (eligible k)))) a.1

def system (M Q : ℕ) : Block.System M 4 (Header M) Stat where
  weight := weight Q
  bound e t := by
    cases t with
    | none => exact (by decide : 1 ≤ 4)
    | some t =>
      have eq : (∑ _i : Port, (1:ℕ)) = 4 := by simp [Port]
      apply le_trans _ eq.le
      exact sum_le_sum fun i _ => by split <;> decide
  check := Check Q

end SumProductProof.Separator.Round

end

