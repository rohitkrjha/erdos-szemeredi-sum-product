import ContractingMeans

/- Iteration does not increase any average menu cost. -/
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

include h k a b in
lemma update : Average p J (z.pull (drop k)) (d/2) := by
  refine ⟨h.preserve k a b,h.permutation k a b,h.shrink k a b,?_⟩
  intro I _ f A
  let F (j : J) := r.pull (fun i => (f i,j)) A
  have v (j : J) : (n:ℝ) * ((z.pull (drop k)).pull (fun i => (f i,j))) A ≤
      ∑ i, F (slot k j i) := by
    rw [Tariff.pull_twice]
    have t := a.jensen (fun i => drop k (f i,j)) A
    rw [Fintype.card_fin] at t
    exact t
  have s := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => v j)
  rw [← Finset.mul_sum,Omit.total k F] at s
  have hn : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  exact (le_of_mul_le_mul_left s hn).trans (h.jensen f A)

def Makes (J : Type) [Fintype J] : Prop :=
  ∀ (S : Type) [Nonempty S] (p : Tariff S), ∃ r, Bary p J r

include k b in
lemma repeated [Nonempty J] [Nonempty S] (p : Tariff S) (ih : Makes (Fin n)) (m : ℕ) :
    ∃ r, Average p J r ((1/2)^m) := by
  induction m with
  | zero => rw [pow_zero];exact first p
  | succ m old =>
    obtain ⟨r,h⟩ := old
    obtain ⟨z,t⟩ := ih _ r
    rw [pow_succ,mul_one_div]
    exact ⟨_,h.update k t b⟩

lemma limited [Nonempty J] [Nonempty S] {r : ℕ → Tariff (Family J S)} {d : ℕ → ℝ}
    (v : ∀ m, Average p J (r m) (d m)) : Limited r atTop := by
  let s := Classical.arbitrary S
  let l := Classical.arbitrary J
  apply Limited.basepoint (fixed J s,l)
  rintro ⟨x,j⟩
  refine ⟨∑ i, p.gap (x i) s,Eventually.of_forall fun m => ?_⟩
  rw [(r m).gap_swap]
  exact (Finset.single_le_sum (f:=fun i => (r m).gap (x,i) (fixed J s,l))
    (fun _ _ => (r m).gap_pos ..) (Finset.mem_univ j)).trans ((v m).columns x s l)


end
end Ledger.Average
