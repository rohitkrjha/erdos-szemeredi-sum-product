import PriceMeans

/- Approximate symmetric means as families of sites indexed by lists and one marked entry. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S I J R : Type} {p : Tariff S} {q : Tariff R} {n m : ℕ}

variable [Fintype J]
abbrev Family (J S : Type) := (J → S) × J
abbrev col (j : J) (x : J → S) : Family J S := (x,j)

structure Average (p : Tariff S) (J : Type) [Fintype J] (r : Tariff (Family J S)) (d : ℝ) : Prop where
  keep (j : J) : r.pull (col j ∘ fixed J) = p
  perm (x : J → S) (e : Equiv.Perm J) (i : J) :
    r.gap (x ∘ e,i) (x,e i) = 0
  diam (x : J → S) (i j : J) : r.gap (x,i) (x,j) ≤ d*p.gap (x i) (x j)
  jensen {I : Type} [Nonempty I] (f : I → J → S) (A : Menu I) :
    (∑ j, r.pull (fun i => (f i,j)) A) ≤ ∑ j, p.pull (fun i => f i j) A

namespace Average
variable {r : Tariff (Family J S)} {d : ℝ}

lemma first (p : Tariff S) : ∃ r, Average p J r 1 := by
  let e := fun a : Family J S => a.1 a.2
  refine ⟨p.pull e,?_⟩
  constructor
  · intro j
    rw [Tariff.pull_twice]
    exact p.pull_id
  · intro x f i
    rw [Tariff.pull_gap]
    exact p.gap_self _
  · intro x i j
    rw [Tariff.pull_gap,one_mul]
  intro I _ f A
  exact Finset.sum_le_sum fun j _ => by rw [Tariff.pull_twice];exact le_rfl

lemma constants (h : Average p J r d) (s : S) (i j : J) :
    r.gap (fixed J s,i) (fixed J s,j) = 0 := by
  have b := h.diam (fixed J s) i j
  simp only [fixed,p.gap_self,mul_zero] at b
  exact le_antisymm b (r.gap_pos ..)

lemma columns (h : Average p J r d) (x : J → S) (s : S) (l : J) :
    ∑ j, r.gap (x,j) (fixed J s,l) ≤ ∑ j, p.gap (x j) s := by
  have k := h.jensen (ports x (fixed J s)) (Menu.just (Tile.edge false true (Fin 2)))
  change (∑ j, (r.pull _).tile _) ≤ ∑ j, (p.pull _).tile _ at k
  simp only [Tariff.edge_width,Tariff.pull_gap,ports,← Finset.sum_mul] at k
  have t (j : J) : r.gap (x,j) (fixed J s,l) = r.gap (x,j) (fixed J s,j) :=
    Tariff.gap_eq (r.gap_self _) (h.constants ..)
  simp only [t]
  exact le_of_mul_le_mul_right k (Real.log_pos (by norm_num))
end Average


end
end Ledger
