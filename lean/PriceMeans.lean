import GeometricReduction

/- Symmetric means in an extended tariff. Jensen's inequality applies to every menu. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S I J R : Type} {p : Tariff S} {q : Tariff R} {n m : ℕ}

def fixed (J : Type) (s : S) : J → S := fun _ => s

lemma Tariff.pull_eq {f g : I → S} (h : ∀ i, p.gap (f i) (g i) = 0) : p.pull f = p.pull g := by
  apply Tariff.ext
  exact p.pull f |>.equal (fun U => (p.zero_moves U (fun i _ => h i)).symm)

structure Bary (p : Tariff S) (J : Type) [Fintype J] (r : Tariff (J → S)) : Prop where
  keep : r.pull (fixed J) = p
  symmetric (x : J → S) (e : Equiv.Perm J) : r.gap x (x ∘ e) = 0
  jensen {I : Type} [Nonempty I] (f : I → J → S) (A : Menu I) :
    Fintype.card J * r.pull f A ≤ ∑ j, p.pull (fun i => f i j) A

namespace Bary
variable [Fintype J] {r : Tariff (J → S)} (h : Bary p J r)
include h

lemma pair (x y : J → S) :
    Fintype.card J * r.gap x y ≤ ∑ j, p.gap (x j) (y j) := by
  have k := h.jensen (ports x y) (Menu.just (Tile.edge false true (Fin 2)))
  change _ * (r.pull _).tile _ ≤ ∑ j, (p.pull (fun i => ports x y i j)).tile _ at k
  simp only [Tariff.edge_width,Tariff.pull_gap,ports,← Finset.sum_mul,← mul_assoc] at k
  exact le_of_mul_le_mul_right k (Real.log_pos (by norm_num))

lemma matched (x y : J → S) (e : Equiv.Perm J) :
    Fintype.card J * r.gap x y ≤ ∑ j, p.gap (x j) (y (e j)) := by
  rw [Tariff.gap_eq (r.gap_self x) (h.symmetric y e)]
  exact h.pair _ _

lemma together [Nonempty J] {x y : J → S} (e : Equiv.Perm J)
    (g : ∀ i, p.gap (x i) (y (e i)) = 0) : r.gap x y = 0 := by
  have u := h.matched x y e
  simp only [g,Finset.sum_const_zero] at u
  exact le_antisymm (by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (Fintype.card J:ℝ))).mp
    rwa [mul_zero]) (r.gap_pos ..)
end Bary


end
end Ledger
