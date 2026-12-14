import GeometricReduction

/- A four-terminal network. The local label at a terminal comes from its two incident wires. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Square
noncomputable section
open Classical
open Real (log exp)

open Dyad Menu Filter
open scoped Pointwise
variable {X Y Z K : Type} {w u v m n i j c b : ℕ}

abbrev Site := Fin 4
abbrev Label (n : ℕ) := Fin (2^n)
abbrev Table (X K : Type) (u v : ℕ) := X → Label u → Label v → K

def value [CommSemiring K] (A B C D : Table X K u v) (x : X) : K :=
  ∑ i, ∑ j, ∑ a, ∑ b, A x i b * B x i a * C x j a * D x j b

def Local (P : Board Site X) (s : Site) (A : Table X K u v) :=
  ∀ i a, P.At s (fun x => A x i a)

def Fits (A : Table X ℤ u v) (c : ℕ) := ∀ x i j, |(A x i j : ℝ)| ≤ box c

def Has (P : Board Site X) (f : X → ℤ) (n c : ℕ) :=
  ∃ (u v : ℕ) (_ : u+v = n) (d : ℕ) (_ : 0 < d) (_ : (d:ℝ) ≤ box c)
    (A B C D : Table X ℤ u v),
    Local P 0 A ∧ Local P 1 B ∧ Local P 2 C ∧ Local P 3 D ∧
    Fits A c ∧ Fits B c ∧ Fits C c ∧ Fits D c ∧
    ∀ x, (d:ℤ) * f x = value A B C D x

def Supported (x : Tile Site) (n c : ℕ) := Has x.read.B x.read.x n c

def split (u v : ℕ) : Label (u+v) ≃ Label u × Label v :=
  Fintype.equivOfCardEq (by simp [Label,pow_add])

lemma fuse [CommSemiring K] (f : Label u → K) (g : Label v → K) :
    (∑ i, f i) * ∑ j, g j =
      ∑ k, f ((split u v k).1) * g ((split u v k).2) := by
  rw [← Equiv.sum_comp (split u v).symm]
  simp only [Equiv.apply_symm_apply,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

def join [Mul K] (A : Table X K u v) (A' : Table Y K i j) : Table (X × Y) K (u+i) (v+j) :=
  fun x r s => A x.1 (split u i r).1 (split v j s).1 * A' x.2 (split u i r).2 (split v j s).2

lemma product [CommSemiring K] (A B C D : Table X K u v) (A' B' C' D' : Table Y K i j)
    (x : X × Y) :
    value (join A A') (join B B') (join C C') (join D D') x =
      value A B C D x.1 * value A' B' C' D' x.2 := by
  unfold value
  simp only [fuse]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  unfold join
  ac_rfl


end
end Ledger.Square
