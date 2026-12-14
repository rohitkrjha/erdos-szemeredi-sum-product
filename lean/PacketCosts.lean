import SymbolCost
import PacketWitness

/- The packet provides simultaneous horizontal and vertical
expansions for the very same residue array. -/
set_option autoImplicit false
set_option maxHeartbeats 1060000
namespace PacketCosts
noncomputable section
open Classical Finset SeparationCost HybridWords SymbolCost
open Real (log exp)
variable {I J D U W X Y L : Type} [Fintype J] [DecidableEq J]
    [Fintype D] [Fintype U] [DecidableEq W] {p r v k l a : ℕ}
    [Fact p.Prime] {β : ℝ}
    {S : I → L → Matrix U W ℤ} {q : L} {A : I → J → Matrix D D ℤ}
    {x : D → X} {y : D → Y}
    (w : PacketWitness.Witness I J L X Y p S q A x y a k l r v β)

def bottom (i : I) (j : J) (u : D × w.B) (z : D × w.V) :=
  (A i j z.1 u.1 : ZMod p) * w.G i j (y z.1) z.2 u.2

def diff (i : I) (j : J) (u : D × w.B) (z : D × w.V) :=
  (A i j z.1 u.1 : ZMod p) * (w.F (x u.1) z.2 u.2 - w.G i j (y z.1) z.2 u.2)

def errors := tail (bottom w) (diff w) β

lemma dimension {n m c r : ℕ} (hm : 0 < m)
    (h : n*2^r ≤ c*m) {u : ℝ} (hc : (c:ℝ) ≤ exp (r*log 2-u)) :
    (n:ℝ) ≤ exp (log m-u) := by
  have he : (n:ℝ)*2^r ≤ (c:ℝ)*m := by exact_mod_cast h
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2^r)
  refine (he.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))).trans_eq ?_
  rw [show (r:ℝ)*log 2-u = (r:ℝ)*log 2 + (-u) by ring, Real.exp_add,Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0:ℝ)<2),Real.exp_sub,Real.exp_log (by positivity), Real.exp_neg]
  ring

def gain (β c : ℝ) := β*c/2 - 2*log 2

variable [Fintype I] [Nonempty D]

theorem across {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hk : (k:ℝ) ≤ exp (r*log 2-c)) (hl : (l:ℝ) ≤ exp (v*log 2-d))
    (hi : log (Fintype.card I) ≤ β * Fintype.card J * (d-c)/2) :
    Bound (work J (D × w.B) - Fintype.card J * gain β c) (errors w) := by
  choose E G he hg hs using w.costs
  let P := fun i j (u : D × w.B) (z : D × w.V) => E j i z u
  let Q := fun i j (u : D × w.B) (z : D × w.V) => G j i z u
  refine horizontal (E:=P) (G:=Q) (bottom w) ?_ ?_ ?_ hc hd hi
  · intro i j u z
    exact congrArg (fun M => M z u) (he j i)
  · intro j
    refine ⟨_,dimension Fintype.card_pos (hg j) hk,?_⟩
    exact (Separate.of_matrix (MatrixCoding.stack (E j))).swap
  · intro i j
    exact ⟨_,dimension Fintype.card_pos (hs j i) hl,(Separate.of_matrix (G j i)).swap⟩

omit [Nonempty D] in
theorem up [Fintype X] [Fintype Y] :
    Bound (log (Fintype.card I) + Fintype.card J *
      (log (Fintype.card (X ⊕ Y)) + log 2)) (upright (errors w)) := by
  have h := fun i j => symbols (fun z u => (A i j z u:ZMod p)) x y
    (fun z a b => w.F z a b) (fun z a b => w.G i j z a b)
  exact vertical (A:=diff w) (P:=bottom w) (fun i j => (h i j).1) (fun i j => (h i j).2) β

end
end PacketCosts
