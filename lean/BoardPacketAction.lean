import BoardListArrays

/- The action of one packet on a list. The first wire index
is read at A. Its other end and the variable probe row meet at T. -/
set_option autoImplicit false
set_option maxHeartbeats 765000
namespace PacketAction
noncomputable section
open Classical Ledger
open Real (log exp)

open Placement ListArrays
open scoped Kronecker
variable {K I X Y D Q U W B V : Type} [CommSemiring K] [Fintype U] [Fintype V]

abbrev Result (X D Y Q W B : Type) := Index X D Y Q W W × B × B
abbrev Reader (Y B W V U K : Type) := Y → Matrix (B × W) (V × U) K

variable [F : Drawing] in
def disp (g t : ℝ) (X D Y Q W B : Type) : Board Plane (Result X D Y Q W B) :=
  (layout g t X D Y Q W W).prod (Board.wire A (T g) B)

def row (z : Index X D Y Q W W) (u : U) : Index X D Y Q W U :=
  (z.1,z.2.1,z.2.2.1,u)

def act (F : X → Matrix V B K) (Δ : Reader Y B W V U K)
    (R : Index X D Y Q W U → K) (z : Result X D Y Q W B) : K :=
  ∑ c : V × U, R (row z.1 c.2) *
    (F z.1.1.1 c.1 z.2.1 * Δ z.1.1.2.2.2 (z.2.2,z.1.2.2.2) c)

def residual (x : D → X) (y : D → Y) (i : Q → I)
    (E : I → D → D → Matrix V B K) (S : Q → Matrix U W K)
    (Δ : Reader Y B W V U K) (z : Result X D Y Q W B) : K :=
  if z.1.1.1 = x z.1.1.2.1 ∧ z.1.1.2.2.2 = y z.1.1.2.2.1 then
    (Δ z.1.1.2.2.2 * (E (i z.1.2.1) z.1.1.2.1 z.1.1.2.2.1 ⊗ₖ S z.1.2.1))
      (z.2.2,z.1.2.2.2) (z.2.1,z.1.2.2.1)
  else 0
lemma eval (x : D → X) (y : D → Y) (i : Q → I) (F : X → Matrix V B K)
    (Δ : Reader Y B W V U K)
    (A : I → Matrix D D K) (S : Q → Matrix U W K) :
    act F Δ (pile x y (A ∘ i) S) =
      residual x y i (fun l a b => A l b a • F (x a)) S Δ := by
  funext z
  by_cases he : z.1.1.1 = x z.1.1.2.1 ∧ z.1.1.2.2.2 = y z.1.1.2.2.1
  · simp [act,row,pile,tile,he.1,he.2,residual,Matrix.mul_apply,
      Matrix.kroneckerMap_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  simp [act,row,pile,tile,he,residual]

lemma linear {k : Type} [Field k] (x : D → X) (y : D → Y) (i : Q → I)
    (E E' : I → D → D → Matrix V B k) (S : Q → Matrix U W k) (Δ : Reader Y B W V U k) :
    residual x y i E S Δ - residual x y i E' S Δ =
      residual x y i (fun l a b => E l a b - E' l a b) S Δ := by
  funext z
  simp only [Pi.sub_apply,residual]
  split
  · have eq (M N : Matrix V B k) (L : Matrix U W k) :
        (M-N) ⊗ₖ L = M ⊗ₖ L - N ⊗ₖ L := by
      ext
      simp [Matrix.kroneckerMap_apply,sub_mul]
    rw [eq,Matrix.mul_sub,Matrix.sub_apply]
  exact sub_self _

end
end PacketAction
