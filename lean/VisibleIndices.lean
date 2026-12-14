import CrossingCriterion

/- The four local maps on the crossed array each see a single exposed index. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Square
noncomputable section
open Classical
open Real (log exp)

open Dyad Menu Filter
open scoped Pointwise
variable {X Y Z K : Type} {w u v m n i j c b : ℕ}
variable {A B C D : Table (Duo w) ℤ u v}

abbrev ports (w : ℕ) : Board Site (Duo w) :=
  (Board.wire 0 2 (Label w)).prod (Board.wire 1 3 (Label w))

def pin (r : Label w) : Duo w := ((r,r),(r,r))
def view (A : Table (Duo w) ℤ u v) : Table (Label w) ℤ u v := fun r => A (pin r)

def make (k : u+v=w) (A B C D : Table (Duo w) ℤ u v) (z : ℤ) (n : ℕ) : Term w :=
  ⟨u,v,k,fun x i j => z * view A x i j,view B,view C,view D,n⟩

lemma make_bound (k : u+v=w) (a : Fits A c) (b : Fits B c) (f : Fits C c) (g : Fits D c)
    {z : ℤ} (hz : |(z:ℝ)| ≤ box (n+n)) :
    (make k A B C D z n).small (n+n+c) := by
  have h {T : Table (Duo w) ℤ u v} (t : Fits T c) : Fits (view T) (n+n+c) :=
    fun x i j => t.mono (Nat.le_add_left ..) (pin x) i j
  refine ⟨Nat.le_trans (Nat.le_add_left n n) (Nat.le_add_right _ _),?_,h b,h f,h g⟩
  intro x i j
  change |((z*view A x i j:ℤ):ℝ)| ≤ _
  rw [Int.cast_mul,abs_mul,Dyad.add]
  exact mul_le_mul hz (a (pin x) _ _) (abs_nonneg _) (pos _).le

lemma make_value (k : u+v=w) (a : Local (ports w) 0 A) (b : Local (ports w) 1 B)
    (f : Local (ports w) 2 C) (g : Local (ports w) 3 D)
    (z : ℤ) (n : ℕ) (x : Duo w) : (make k A B C D z n).total x = z*value A B C D x := by
  have l : (ports w).rel 0 (pin x.1.1) x := by simp [ports,Board.wire,pin,Site]
  have r : (ports w).rel 1 (pin x.2.1) x := by simp [ports,Board.wire,pin,Site]
  have m : (ports w).rel 2 (pin x.1.2) x := by simp [ports,Board.wire,pin,Site]
  have h : (ports w).rel 3 (pin x.2.2) x := by simp [ports,Board.wire,pin,Site]
  simp only [Term.total,make,view,value,Finset.mul_sum]
  iterate 4 (apply Finset.sum_congr rfl; intro _ _)
  have ea (i j) : A (pin x.1.1) i j = A x i j := a i j _ _ l
  have eb (i j) : B (pin x.2.1) i j = B x i j := b i j _ _ r
  have ec (i j) : C (pin x.1.2) i j = C x i j := f i j _ _ m
  have ed (i j) : D (pin x.2.2) i j = D x i j := g i j _ _ h
  rw [ea,eb,ec,ed]
  ring


end
end Ledger.Square
