import TraceDivisibility
import MapAction

/- Chapter 7. Every output of an integral-algebra kernel on a divisible input retains all input factors of two under the trace. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}

variable {S X Y : Type} {m n : ℕ} {D : Finset S}

def RingMap (u : Fin (d+1) → X → ℝ) := ∀ x, (fun i => u i x) ∈ alg d

lemma RingMap.const (d : ℕ) (f : X → ℤ) : RingMap (fun _ : Fin (d+1) => fun x => (f x:ℝ)) := by
  intro x
  change (f x:Row d) ∈ alg d
  simp

lemma RingMap.lifted (a : S → X → Coef d) (m : ℕ) (D : Finset S) :
    RingMap (realMap a m D) := by
  intro x
  have e : (fun i => realMap a m D i x) = ∏ s ∈ D, evalZ m (a s x) := by
    ext; simp only [realMap,Finset.prod_apply]
  rw [e]
  exact (alg d).prod_mem (fun s _ => evalZ_mem m (a s x))

lemma RingMap.sub {u v : Fin (d+1) → X → ℝ} (h : RingMap u) (k : RingMap v) :
    RingMap (u-v) := fun x => (alg d).sub_mem (h x) (k x)

lemma RingMap.action [Fintype X] {u : Fin (d+1) → X × Y → ℝ} (h : RingMap u)
    {f : X → ℤ} (hf : ∀ x, (2:ℤ)^n ∣ f x) (y : Y) :
    Multiple n (fun i => act f (u i) y) := by
  exact Multiple.sum (fun x i => (f x:ℝ) * u i (x,y))
    (fun x => (Multiple.int (d:=d) (hf x)).scale (h _))

lemma divisible_pow {f : X → ℤ} (hf : ∀ x, (2:ℤ)^n ∣ f x)
    (m : ℕ) (x : Fin m → X) : (2:ℤ)^(m*n) ∣ tpow f m x := by
  rw [Nat.mul_comm,pow_mul,show ((2:ℤ)^n)^m = ∏ _ : Fin m, (2:ℤ)^n by simp]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hf (x i)

end Ledger.Lift

end

