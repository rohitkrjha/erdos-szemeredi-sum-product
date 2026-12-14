import CrossingProof.GradedAmounts
import CrossingProof.GradedAccess
import CrossingProof.Partition

/- Chapter 8. §8.3. Binary codes for the actual round certificate. Each of the 64 candidate keys has a copy of both counters, plus a statistic checking that copy. -/
set_option autoImplicit false
set_option maxHeartbeats 1420000
noncomputable section
open Classical
namespace SumProductProof.Separator.Fast

open SumProductProof.Graded
variable {M Q t n : ℕ} {σ : Type} {S : Source σ} {b : Budget}

abbrev port := Codec.fin 4
abbrev label (M : ℕ) := (Codec.fin M).prod port
abbrev sumRow (M : ℕ) : Codec (Round.sums M).alphabet :=
  (label M).prod ((Codec.fin (M*4+1)).prod (Codec.fin (M*4+1)))
abbrev data (M : ℕ) : Codec (Round.Data M) :=
  (Codec.fin (M+1)).prod (Codec.fin (4*M+1))
abbrev header (M : ℕ) : Codec (Round.Header M) :=
  (Codec.fin M).prod ((data M).prod ((Codec.pi fun _ : Trial => Codec.fin M).prod
    (Codec.pi fun _ : Trial => data M)))
abbrev round (M : ℕ) : Codec (Round.Label M) :=
  (header M).prod (Codec.pi fun _ : Round.Stat => sumRow M)
abbrev roundInput (M : ℕ) := (Codec.fin M).prod ((Codec.fin M).prod (round M))
abbrev alphabet (M t : ℕ) : Codec (Label M t) :=
  (Codec.pi fun _ : Fin (t+1) => Codec.fin M).prod (Codec.pi fun _ : Fin t => round M)
abbrev input (M t : ℕ) := (Codec.fin M).prod (alphabet M t)

structure Info (S : Source σ) (n : ℕ) {α : Type} (c : Codec α) (e : σ → Env α) : Prop where
  self : Access S n c (fun s => (e s).self)
  nbr : ∀ i, Access S n c (fun s => ((e s).nbr i).1)
  side : ∀ i, Access S n port (fun s => ((e s).nbr i).2)

lemma small (k : ℕ) (e : k ≤ 4096 := by decide) : k ≤ 2 ^ b.fuel 0 :=
  (e.trans (b.big _)).trans Nat.lt_two_pow_self.le
lemma ports : Nat.card Port ≤ b.fuel 0 := by rw [Nat.card_fin]; exact le_trans (by decide) (b.big _)
lemma trials : Nat.card Trial ≤ b.fuel 0 := by rw [Nat.card_fin]; exact le_trans (by decide) (b.big _)
lemma stats : Nat.card Round.Stat ≤ b.fuel 0 := by
  rw [Round.stat_card]
  exact le_trans (by decide) (b.big _)

lemma recognize (room : 4*M+1 ≤ 2 ^ b.fuel 0) (time : t+1 ≤ b.fuel 0) :
    Recognize b 9 (alphabet M t) := by
  have key := Recognize.fin b M (by omega)
  have d := (Recognize.fin b (M+1) (by omega)).prod (Recognize.fin b _ room)
  have head := key.prod (d.prod ((key.array trials).prod (d.array trials)))
  have total := Recognize.fin b (M*4+1) (by omega)
  have row := (key.prod (Recognize.fin b 4 (small 4))).prod (total.prod total)
  have single := head.prod (row.array stats)
  have ek : Nat.card (Fin (t+1)) ≤ b.fuel 0 := by simpa
  have es : Nat.card (Fin t) ≤ b.fuel 0 := by rw [Nat.card_fin]; omega
  exact (key.array ek).prod (single.array es)

lemma add4 {x : Port → σ → ℕ} (h : ∀ i, Amount S n (x i)) :
    Amount S (n+3) (fun s => ∑ i, x i s) := by
  simp only [Fin.sum_univ_four]
  exact ((((h 0).add (h 1)).add (h 2)).add (h 3)).mono (by omega)

lemma port_const (i : Port) : Access S 1 port (fun _ => i) :=
  ⟨by rw [port,Codec.len_fin]; exact (show Nat.clog 2 4 ≤ 4096 by decide).trans (S.b.wide _),.const i⟩

end SumProductProof.Separator.Fast

end

