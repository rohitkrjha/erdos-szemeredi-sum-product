import CrossingProof.Neighbors

/- Chapter 8. §8.3. Unique solutions of local equations whose dependencies have strictly smaller rank. A node chooses the first port giving a shortest path to the leader. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator

lemma triangular {I A : Type} [Nonempty A] {r : I → I → Prop} (order : WellFounded r)
    (F : (I → A) → I → A) (dep : ∀ i f g, (∀ j, r j i → f j = g j) → F f i = F g i) :
    ∃! f, ∀ i, f i = F f i := by
  let extend (i) (v : ∀ j, r j i → A) (j) := if h : r j i then v j h else Classical.ofNonempty
  let op i (v : ∀ j, r j i → A) := F (extend i v) i
  let f := order.fix (C:=fun _ => A) op
  have eq (i) : f i = F f i :=
    (order.fix_eq op i).trans (dep i _ _ fun j h => dite_eq_left h)
  refine ⟨f,eq,fun g e => funext fun i => ?_⟩
  induction i using order.induction with
  | h i ih => exact (e i).trans ((dep i g f ih).trans (eq i).symm)

namespace Parent

abbrev Label (M : ℕ) := Fin M × Port

variable {M : ℕ}
def depth (x : Label M) := x.1.val

def Test (e : Env (Label M)) (root : Bool) : Prop :=
  (∀ i, depth e.self ≤ depth (e.nbr i).1 + 1) ∧
  (root = true → depth e.self = 0 ∧ e.self.2 = 0) ∧
  (root = false → depth e.self = depth (e.nbr e.self.2).1 + 1 ∧
    ∀ i, depth e.self = depth (e.nbr i).1 + 1 → e.self.2 ≤ i)

def Valid {V : Type} (G : Map V) (root : V → Bool) (p : V → Label M) :=
  ∀ v, Test (G.env p v) (root v)

inductive Path {V : Type} (G : Map V) (root : V → Bool) : V → ℕ → Prop
  | nil (x) : root x = true → Path G root x 0
  | step {v y n} : G.Adj v y → Path G root y n → Path G root v (n+1)

end Parent

end SumProductProof.Separator

end

