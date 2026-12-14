import CrossingProof.SortRec
import CrossingProof.CircleCuts
import CrossingProof.SortedSlots

/- Chapter 8. §8.5. Prove the binary merge by induction on the width. A rising word followed by a falling one is a circular interval. Thresholding the output then proves sorting for every linear order. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Bitonic

open SumProductProof.Host
variable {α β : Type} {b n : ℕ}

def circle (b s k : ℕ) : Block b Bool := fun i => arc (2^b) s k i.val
def run (b : ℕ) (u : Bool) (k : ℕ) : Block b Bool := fun i =>
  if u then decide (2^b-k ≤ i.val) else decide (i.val < k)

lemma divide (b s k : ℕ) (u : Bool) :
    pair u (circle (b+1) s k) =
      circle b s (if u then k-2^b else min k (2^b)) := by
  funext i
  have split := split_arc (by positivity : 0 < (2:ℕ)^b) s k i.val
  simp only [pair,choose,circle,left,right,twice]
  cases u
  · exact split.2
  · exact split.1

lemma merge_circle (b s k : ℕ) (u : Bool) (e : k ≤ 2^b) :
    merge b u (circle b s k) = run b u k := by
  induction b generalizing k with
  | zero =>
    funext i
    have r : i.val = 0 := by have := i.isLt; simp at this; omega
    cases u <;> simp [merge,circle,arc,run] <;> omega
  | succ b ih =>
    have := twice b
    have g (v : Bool) : (if v then k-2^b else min k (2^b)) ≤ 2^b := by split <;> omega
    rw [merge,divide,divide,ih _ (g u),ih _ (g (!u))]
    apply halves <;> simp only [join_first,join_second] <;> funext i
    all_goals
      have := i.isLt
      cases u <;> simp only [Function.comp_apply,run,left,right,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,ite_false,ite_true] <;> apply decide_eq_decide.mpr <;> omega

lemma join_runs (k l : ℕ) (a : k ≤ 2^b) (d : l ≤ 2^b) :
    join (run b true k) (run b false l) = circle (b+1) (2^b+k) (k+l) := by
  funext i
  have r := joined_arc a d (i:=i.val) (i.isLt.trans_eq (twice b))
  change _ = arc (2^(b+1)) _ _ _
  simp only [twice,r]
  unfold join
  split <;> rfl

lemma sorted_binary (u : Bool) (x : Block b Bool) : ∃ k ≤ 2^b, sort b u x = run b u k := by
  induction b generalizing u with
  | zero =>
    refine ⟨(x 0).toNat,by cases x 0 <;> decide,?_⟩
    funext i
    have g : i = 0 := Fin.ext (by have := i.isLt; simp at this; omega)
    rw [g]
    cases e : x 0 <;> cases u <;> simp [sort,run,e]
  | succ b ih =>
    obtain ⟨k,a,h⟩ := ih true (x ∘ left)
    obtain ⟨l,d,g⟩ := ih false (x ∘ right)
    have p : k+l ≤ 2^(b+1) := by rw [twice]; omega
    exact ⟨k+l,p,by rw [sort,h,g,join_runs k l a d,merge_circle _ _ _ _ p]⟩

lemma monotone [LinearOrder α] (x : Block b α) : Monotone (sort b true x) := by
  intro i j h
  let f (a : α) := decide (sort b true x i ≤ a)
  have m : Monotone f := by
    intro a b g
    exact Bool.le_iff_imp.mpr (by simp only [f,decide_eq_true_eq]; exact fun e => e.trans g)
  obtain ⟨k,_,e⟩ := sorted_binary true (f ∘ x)
  have v := (observe_sort m true x).trans e
  have at_pos (r) : sort b true x i ≤ sort b true x r ↔ 2^b-k ≤ r.val :=
    decide_eq_decide.mp (congrFun v r)
  exact (at_pos j).mpr (((at_pos i).mp le_rfl).trans h)

lemma fixed [LinearOrder α] (x : Block b α) : sort b true x = x ↔ Monotone x := by
  constructor
  · intro h
    exact h ▸ monotone x
  intro h
  have e (f : α → ℤ) := sort_value f true x
  exact funext fun i => le_antisymm (Slots.at_cut h (monotone x) (fun f => (e f).symm) i)
    (Slots.at_cut (monotone x) h e i)

end SumProductProof.Bitonic

end

