import LatticeRadius
import BoundaryDrift
import LinearDeficits

/- Summing local price tests across one box. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}

def localize {I : Type} (q : Tariff Grid) (v : I → Grid) (x : Grid) : Tariff I :=
  q.pull (fun a => x + v a)

def Work {I : Type} (q : Tariff Grid) (v : I → Grid) (n : ℕ) (T : Pack I) :=
  ∑ i : Box n, (localize q v (atGrid i)).cost T

def tight (q : Tariff Grid) (F : Grid →+ E) (R B : ℝ) : Prop :=
  ∀ y, size y ≤ R → ∀ z, size z ≤ R → dist (F y) (F z) ≤ q.gap y z + B

variable {A : ℝ} {L : Finset (E × E)} {q : Tariff Grid}

lemma accumulation
    (u : ∀ x, size x ≤ 2 * n → p.cost T ≤ (localize q v x).cost T + 1 +
      A * ∑ a ∈ L, (dist (F (v a.1)) (F (v a.2)) - (localize q v x).gap a.1 a.2))
    (hA : 0 ≤ A) (hm : 0 ≤ M) (hb : 0 ≤ B) (w : tight q F (2*n+M) B)
    (bounds : ∀ a ∈ L, size (v a.1) ≤ M ∧ size (v a.2) ≤ M) :
    (n:ℝ)^2 * (p.cost T - 1) ≤ Work q v n T +
       (A * ∑ a ∈ L, size (v a.2 - v a.1)) * (n * (2*B)) := by
  obtain ⟨K,kg⟩ := covers (2*n+M)
  have k : K.Nonempty := ⟨0,(kg _).mpr (by simp [size]; positivity)⟩
  have y (z : Grid) (hz : size z ≤ M) (i : Box n) : atGrid i + z ∈ K :=
    (kg _).mpr ((size_add ..).trans (add_le_add (size_index i) hz))
  have a (l : E × E) (hl : l ∈ L) := drift (g:=id) (p:=q) (F:=F) k hb
    (fun y hy z hz => w y ((kg _).mp hy) z ((kg _).mp hz))
    (v l.1) (v l.2) n (y _ (bounds _ hl).1) (y _ (bounds _ hl).2)
  have c := Finset.sum_le_sum a
  rw [← Finset.sum_mul] at c
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => u _ (size_index (n:=n) i))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_comm
    (s:=Finset.univ) (t:=L)] at b
  simp only [localize,Tariff.pull_gap,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Box,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at b
  simp only [id_eq,Box] at c
  unfold Work localize
  linarith only [b,mul_le_mul_of_nonneg_left c hA]


end
end Ledger.Smooth
