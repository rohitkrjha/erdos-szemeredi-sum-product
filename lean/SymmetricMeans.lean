import MeanFamilies
import BinaryMeans

/- Convergence by compactness and existence of all simultaneous means. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S I J R : Type} {p : Tariff S} {q : Tariff R} {n m : ℕ}

namespace Average
variable [Fintype J] [Nonempty J]

lemma advance [Nonempty S] (p : Tariff S) (k : Fintype.card J = n+1)
    (b : 2 ≤ n) (ih : Makes (Fin n)) : ∃ q, Bary p J q := by
  choose r h using repeated k b p ih
  obtain ⟨F,_,g,q,u⟩ := (limited h).select
  let j := Classical.arbitrary J
  have e (x : J → S) (a l : J) : q.gap (x,a) (x,l) = 0 := by
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    have d := le_of_tendsto_of_tendsto (u.gap (x,a) (x,l))
      ((t.mono_left g).mul_const (p.gap (x a) (x l))) (Eventually.of_forall fun m => (h m).diam x a l)
    simpa only [zero_mul] using le_antisymm d (by simpa using q.gap_pos (x,a) (x,l))
  refine ⟨q.pull (col j),?_,?_,?_⟩
  · rw [Tariff.pull_twice]
    exact u.preserves (fun A => Eventually.of_forall fun m => by rw [(h m).keep])
  · intro x d
    rw [Tariff.pull_gap,q.gap_swap]
    have z : q.gap (x ∘ d,j) (x,d j) = 0 :=
      tendsto_nhds_unique_of_eventuallyEq (u.gap ..) tendsto_const_nhds
        (Eventually.of_forall fun m => (h m).perm ..)
    exact (Tariff.gap_eq (q.gap_self (x ∘ d,j)) (e x j (d j))).trans z
  intro I _ f A
  let v := fun (l : J) (i : I) => (f i,l)
  have t (l : J) := (u.pull (v l)) A
  have w := le_of_tendsto (tendsto_finsetSum Finset.univ (fun l _ => t l))
    (Eventually.of_forall fun m => (h m).jensen f A)
  have d (l : J) : q.pull (v l) = q.pull (v j) :=
    Tariff.pull_eq fun i => e (f i) l j
  simp only [d,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at w
  rw [Tariff.pull_twice]
  exact w

theorem all_sizes (n : ℕ) : ∀ (J : Type) [Fintype J] [Nonempty J],
    Fintype.card J = n → Makes J := by
  induction n with
  | zero =>
    intro J _ _ h
    exact (Fintype.card_pos.ne' h).elim
  | succ n ih =>
    intro J _ _ h S _ p
    by_cases a : n = 0
    · exact Bary.first p (by omega)
    by_cases b : n = 1
    · exact Bary.second p (by omega)
    let : NeZero n := ⟨a⟩
    exact advance p h (by omega) (ih (Fin n) (Fintype.card_fin _))
end Average

theorem Tariff.means [Nonempty S] (p : Tariff S) (J : Type) [Fintype J] [Nonempty J] :
    ∃ r, Bary p J r :=
  Average.all_sizes _ J rfl _ p


end
end Ledger
