import CrossingProof.GradedTests
import CrossingProof.FinCheck

/- Chapter 8. §8.3. Control of magnitudes and bit costs for natural counters. Each multiplication is paid for at the full width of its result. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Graded

variable {σ α β I : Type} {b : Budget} {S : Source σ} {n m l k : ℕ}
variable {c : Codec α} {d : Codec β} {P Q : σ → Prop}

structure Amount (S : Source σ) (n : ℕ) (x : σ → ℕ) : Prop where
  bound : ∀ s, x s ≤ 2 ^ S.b.span n
  digits : NDigits S.b.w S.inputs (S.b.fuel n) x

lemma Recognize.fin (b : Budget) (k : ℕ) (e : k ≤ 2^b.fuel 0) : Recognize b 1 (Codec.fin k) := by
  have := (Nat.clog_le_iff_le_pow (by decide)).mpr e
  have := b.big 0
  have : 4096*b.fuel 0 ≤ b.fuel 1 := b.jump 0
  exact ⟨(Codec.fast_fin k).mono (by omega)⟩
lemma Access.val {x : σ → Fin k} (h : Access S n (Codec.fin k) x) :
    Amount S n (fun s => (x s).val) := by
  have e := h.len
  rw [Codec.len_fin, Nat.clog_le_iff_le_pow (by decide)] at e
  exact ⟨fun s => (x s).isLt.le.trans e, h.easy.fin_val⟩

namespace Amount
variable {x y : σ → ℕ}
lemma mono (h : Amount S n x) (e : n ≤ m) : Amount S m x :=
  ⟨fun s => (h.bound s).trans (Nat.pow_le_pow_right (by decide) (S.b.span_mono e)),
    h.digits.mono (S.b.mono e)⟩
lemma const (a : ℕ) (e : a ≤ 2^S.b.fuel 0) : Amount S 0 (fun _ => a) := ⟨fun _ => by rwa [S.b.same],.const a⟩
lemma tiny (a : ℕ) (e : a ≤ 4096 := by decide) : Amount S 0 (fun _ => a) :=
  const a ((e.trans (S.b.big _)).trans Nat.lt_two_pow_self.le)
lemma ite [DecidablePred P] (h : Query S n P) (g : Amount S m x) (a : Amount S l y) :
    Amount S (max n (max m l)+1) (fun s => if P s then x s else y s) := by
  constructor
  · intro s
    split
    · exact (g.mono (by omega)).bound s
    · exact (a.mono (by omega)).bound s
  · exact ((Digits.ite h.test g.digits.cast a.digits.cast).mono
      (S.b.add_three ..)).congr (fun s => by by_cases e : P s <;> simp [e])

private lemma add_same (h : Amount S n x) (g : Amount S n y) :
    Amount S (n+1) (fun s => x s + y s) := by
  have bd (s) : x s + y s ≤ 2^(S.b.span n + 1) := by
    rw [pow_succ,mul_two]
    exact Nat.add_le_add (h.bound s) (g.bound s)
  have := S.b.wide n
  have := S.b.step n
  have := S.b.thin n
  exact ⟨fun s => (bd s).trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (h.digits.add g.digits _ bd).mono (S.b.cost (by omega) (by omega)).le⟩

lemma add (h : Amount S n x) (g : Amount S m y) :
    Amount S (max n m + 1) (fun s => x s + y s) :=
  add_same (h.mono (le_max_left ..)) (g.mono (le_max_right ..))
private lemma mul_same (h : Amount S n x) (g : Amount S n y) :
    Amount S (n+1) (fun s => x s * y s) := by
  have bd (s) : x s * y s ≤ 2^(S.b.span n + S.b.span n) := by
    rw [pow_add]
    exact Nat.mul_le_mul (h.bound s) (g.bound s)
  have := S.b.wide n
  have := S.b.step n
  have := S.b.thin n
  exact ⟨fun s => (bd s).trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (h.digits.mul g.digits _ bd).mono (S.b.cost (by omega) (by omega)).le⟩

lemma mul (h : Amount S n x) (g : Amount S m y) :
    Amount S (max n m + 1) (fun s => x s * y s) :=
  mul_same (h.mono (le_max_left ..)) (g.mono (le_max_right ..))
lemma scale (h : Amount S n x) {k : ℕ} (e : k ≤ 2^S.b.fuel 0) :
    Amount S (n+1) (fun s => k * x s) := mul_same ((const k e).mono (Nat.zero_le _)) h
lemma lt (h : Amount S n x) (g : Amount S m y) :
    Query S (max n m + 1) (fun s => x s < y s) := by
  have a := h.mono (le_max_left n m)
  have d := g.mono (le_max_right n m)
  exact ⟨(a.digits.lt d.digits _ a.bound d.bound).mono (S.b.cost (by omega) (by omega)).le⟩
lemma le (h : Amount S n x) (g : Amount S m y) :
    Query S (max n m + 1) (fun s => x s ≤ y s) := by
  have a := h.mono (le_max_left n m)
  have d := g.mono (le_max_right n m)
  exact ⟨(a.digits.le d.digits _ a.bound d.bound).mono (S.b.cost (by omega) (by omega))⟩
lemma eq (h : Amount S n x) (g : Amount S m y) :
    Query S (max n m + 2) (fun s => x s = y s) := by
  have r := (h.le g).and (g.le h)
  rw [max_comm m n,max_self] at r
  exact r.congr fun _ => le_antisymm_iff.symm
end Amount

end SumProductProof.Graded

end

