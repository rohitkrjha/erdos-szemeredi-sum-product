import PacketCore
import RationalInverses
import BoardListArrays
import GoodTerms

/- The stack has one fixed format for the entire proof. Unused
labels are zero. Earlier rows are masked at M, and the distinguished
block has a single tag at the same site. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
namespace ProbeLists
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]
open ListArrays GoodTerms UniformLists
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ Z β Λ v)

abbrev Tag (N : ℕ) (b : Type) := Fin N × Option b
abbrev Column := Fin n → Fin d.d
abbrev Input := Fin n → d.X
abbrev Output := Fin n → d.Y
abbrev Cell := Index (Input d) (Column d) (Output d) (Tag N b) d.W d.U
abbrev Retained := Index (Input d) (Column d) (Output d) (Tag N b) d.W d.W

def disp (g t : ℝ) : Board Plane (Cell d) := layout g t _ _ _ _ _ _
def idealDisp (g t : ℝ) : Board Plane (Retained d) := layout g t _ _ _ _ _ _

def left (x : Column d) : Input d := d.left ∘ x
def right (y : Column d) : Output d := d.right ∘ y
def matrix (i : Fin N) : Matrix (Column d) (Column d) ℤ :=
  Matrix.of fun y x => scalar d.R i x y
def labels (q : Tag N b) := matrix d q.1

def prior (s : ℕ) (q : Tag N b) : Matrix d.U d.W ℤ :=
  if q.1.val < s then d.S q.1 none - d.S q.1 q.2 else 0

def attach {U : Type} (i : Fin N) (S : Matrix U d.W ℤ) (q : Tag N b) : Matrix U d.W ℤ :=
  if q = (i,none) then S else 0

def old (s : ℕ) : Cell d → ℤ :=
  pile (left d) (right d) (labels d) (prior d s)
def target (i : Fin N) : Cell d → ℤ :=
  pile (left d) (right d) (labels d) (attach d i (d.S i none))
def identity (i : Fin N) : Retained d → ℤ :=
  pile (left d) (right d) (labels d) (attach d i 1)

def level (g t : ℝ) := floorCost g t (Input d) (Column d) (Output d) d.W

omit F
lemma ordinary (s : ℕ) (z : Cell d) :
    old d s z = if z.2.1.1.val < s then
      tile (left d) (right d) (matrix d z.2.1.1) z.1 *
        (d.S z.2.1.1 none z.2.2.2 z.2.2.1 - d.S z.2.1.1 z.2.1.2 z.2.2.2 z.2.2.1)
    else 0 := by
  by_cases h : z.2.1.1.val < s <;> simp [old,pile,prior,h,labels]

lemma distinguished (i : Fin N) (z : Cell d) :
    target d i z = if z.2.1 = (i,none) then
      tile (left d) (right d) (matrix d i) z.1 * d.S i none z.2.2.2 z.2.2.1
    else 0 := by
  by_cases h : z.2.1 = (i,none) <;> simp [target,pile,attach,labels,h]

lemma natural {D X : Type} {u : D → X} (h : Uniform u) (n : ℕ) :
    Uniform (fun x : Fin n → D => u ∘ x) := by
  obtain ⟨Z,iZ,nZ,e,he⟩ := h
  let f : (Fin n → D) ≃ (Fin n → X) × (Fin n → Z) := {
    toFun := fun r => (fun j => (e (r j)).1,fun j => (e (r j)).2)
    invFun := fun r j => e.symm (r.1 j,r.2 j)
    left_inv := fun r => funext fun j => by simp
    right_inv := fun r => Prod.ext (funext fun j => by simp) (funext fun j => by simp) }
  exact ⟨Fin n → Z,inferInstance,inferInstance,f,fun r => funext fun j => he (r j)⟩

lemma uniformL : Uniform (left d) := natural d.uniformL n
lemma uniformR : Uniform (right d) := natural d.uniformR n

lemma regular (i : Fin N) :
    ∃ L : Matrix (Column d) (Column d) ℚ, L * (matrix d i).map (Int.cast : ℤ → ℚ) = 1 := by
  choose R hR using fun j => RationalInverses.invert (d.regular i j)
  refine ⟨Matrix.of fun x y => ∏ j, R j (x j) (y j),?_⟩
  ext x y
  have he (j : Fin n) : (∑ z, R j (x j) z * (d.R i j z (y j) : ℚ)) =
      if x j = y j then 1 else 0 := by
    simpa [Matrix.mul_apply,Matrix.one_apply] using congrArg (fun A => A (x j) (y j)) (hR j)
  simp only [Matrix.mul_apply,Matrix.of_apply,Matrix.map_apply,matrix,scalar,Int.cast_prod,
    ← Finset.prod_mul_distrib,Matrix.one_apply]
  refine (Fintype.prod_sum (fun (j:Fin n) (z:Fin d.d) => R j (x j) z * (d.R i j z (y j):ℚ))).symm.trans ?_
  refine (Finset.prod_congr rfl fun j _ => he j).trans ?_
  simp [Finset.prod_boole,funext_iff]

end
end ProbeLists
