import DiscreteDifferences

/- Box sums on the square lattice have first differences controlled by their boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

abbrev Grid := ℤ × ℤ
abbrev Box (r : ℕ) := Fin r × Fin r
def atGrid {r : ℕ} (b : Box r) : Grid := (b.1.val,b.2.val)
def size (v : Grid) : ℝ := |(v.1:ℝ)| + |(v.2:ℝ)|
def sweep (r : ℕ) (f : Grid → ℝ) (x : Grid) := ∑ b : Box r, f (x+atGrid b)

open Filter Topology
variable {n m r j : ℕ} {B C : ℝ}
variable {f : Grid → ℝ} {x v : Grid}

lemma size_nn (v : Grid) : 0 ≤ size v := add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma row (h : ∀ x, |f x| ≤ B) (x v : Grid) (r : ℕ) :
    |∑ i : Fin r, (f (x+v+i.val • v) - f (x+i.val • v))| ≤ 2*B := by
  have e (n : ℕ) : x+v+n • v = x+(n+1) • v := by rw [succ_nsmul',add_assoc]
  simp only [e]
  rw [series (fun n => f (x+n • v)),two_mul]
  exact (abs_sub ..).trans (add_le_add (h _) (h _))

lemma east (h : ∀ x, |f x| ≤ B) (r : ℕ) (x : Grid) :
    |sweep r f (x+(1,0)) - sweep r f x| ≤ r*(2*B) := by
  simp only [sweep,← Finset.sum_sub_distrib,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have g (j : Fin r) := row h (x + (0,(j.val:ℤ))) (1,0) r
  have e (j i : Fin r) : x+(0,(j.val:ℤ))+(1,0)+i.val • ((1,0):Grid) =
      x+(1,0)+atGrid (i,j) := by ext <;> simp [atGrid]
  have u (j i : Fin r) : x+(0,(j.val:ℤ))+i.val • ((1,0):Grid) = x+atGrid (i,j) :=
    by ext <;> simp [atGrid]
  simp only [e,u] at g
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => g j)

lemma north (h : ∀ x, |f x| ≤ B) (r : ℕ) (x : Grid) :
    |sweep r f (x+(0,1)) - sweep r f x| ≤ r*(2*B) := by
  simp only [sweep,← Finset.sum_sub_distrib,Fintype.sum_prod_type]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have g (i : Fin r) := row h (x + ((i.val:ℤ),0)) (0,1) r
  have e (i j : Fin r) : x+((i.val:ℤ),0)+(0,1)+j.val • ((0,1):Grid) =
      x+(0,1)+atGrid (i,j) := by ext <;> simp [atGrid]
  have u (i j : Fin r) : x+((i.val:ℤ),0)+j.val • ((0,1):Grid) = x+atGrid (i,j) :=
    by ext <;> simp [atGrid]
  simp only [e,u] at g
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => g i)

lemma first (h : ∀ x, |f x| ≤ B) (r : ℕ) (x v : Grid) :
    |sweep r f (x+v)-sweep r f x| ≤ size v*(r*(2*B)) := by
  let z := x + v.2 • ((0,1):Grid)
  have e : x+v = z+v.1 • ((1,0):Grid) := by ext <;> simp [z]
  rw [e,size,add_mul]
  exact (abs_sub_le _ (sweep r f z) _).trans
    (add_le_add (walk_int (east h r) z _) (walk_int (north h r) x _))


end
end Ledger.Smooth
