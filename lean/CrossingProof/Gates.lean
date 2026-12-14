import Mathlib

/- Chapter 8. §8.3. Boolean circuits as successive adjunctions of gates. The proof of polynomial size uses w = 0, giving fan-in at most four. This semantic presentation follows OpenAI's Diagonal circuit conventions. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof

abbrev Signals (σ : Type) := Set (σ → Bool)
def available {σ : Type} (s : Signals σ) : Signals σ :=
  s ∪ Set.range (fun b _ => b)

variable {σ : Type}

inductive Makes (w : ℕ) : Signals σ → ℕ → Signals σ → Prop
  | stop {S : Signals σ} {k D} (h : D ⊆ available S) : Makes w S k D
  | step {S : Signals σ} {k D} {n : ℕ} (arity : n ≤ max 4 w)
      (a : Fin n → σ → Bool) (read : ∀ i, a i ∈ available S) (g : (Fin n → Bool) → Bool)
      (tail : Makes w (insert (fun x => g (a · x)) S) k D) : Makes w S (k+1) D

def Bit (w : ℕ) (S : Signals σ) (k : ℕ) (b : σ → Bool) := Makes w S k {b}
def Test (w : ℕ) (S : Signals σ) (k : ℕ) (P : σ → Prop) :=
  Bit w S k (fun s => decide (P s))

def coords (I : Type) : Signals (I → Bool) := Set.range fun i u => u i

variable {S D E : Signals σ} {w k l : ℕ}

lemma available_sup (h : S ⊆ available D) : available S ⊆ available D :=
  Set.union_subset h Set.subset_union_right

lemma available_insert (T : Signals σ) (b : σ → Bool) :
    available (insert b T) = insert b (available T) := by
  ext; simp only [available,Set.mem_union,Set.mem_insert_iff,or_assoc]

namespace Makes

lemma weaken (a : Makes w S k D) {j v} {T F : Signals σ}
    (hw : w ≤ v) (hs : S ⊆ available T) (hk : k ≤ j)
    (hd : F ⊆ D ∪ available T) : Makes v T j F := by
  induction a generalizing T j with
  | stop g =>
    exact .stop (hd.trans (Set.union_subset (g.trans (available_sup hs)) (Set.Subset.refl _)))
  | step n b hb f _ ih =>
    cases j with
    | zero => omega
    | succ j =>
      refine step (n.trans (max_le_max le_rfl hw)) b (fun i => available_sup hs (hb i)) f ?_
      apply ih _ (Nat.le_of_succ_le_succ hk)
      · rw [available_insert]
        exact hd.trans (Set.union_subset_union_right _ (Set.subset_insert _ _))
      rw [available_insert]
      exact Set.insert_subset_insert hs

lemma mono (h : Makes w S k D) (a : k ≤ l) : Makes w S l D :=
  h.weaken le_rfl Set.subset_union_left a Set.subset_union_left

lemma widen (h : Makes w S k D) (a : w ≤ l) : Makes l S k D :=
  h.weaken a Set.subset_union_left le_rfl Set.subset_union_left

lemma more (h : Makes w S k D) (a : S ⊆ E) : Makes w E k D :=
  h.weaken le_rfl (a.trans Set.subset_union_left) le_rfl Set.subset_union_left

lemma sub (h : Makes w S k D) (a : E ⊆ D) : Makes w S k E :=
  h.weaken le_rfl Set.subset_union_left le_rfl (a.trans Set.subset_union_left)

lemma keep (h : Makes w S k D) : Makes w S k (S ∪ D) :=
  h.weaken le_rfl Set.subset_union_left le_rfl (Set.union_subset
    (Set.subset_union_left.trans Set.subset_union_right) Set.subset_union_left)

lemma refl : Makes w S k S := .stop Set.subset_union_left

lemma trans (h : Makes w S k D) (b : Makes w D l E) : Makes w S (k+l) E := by
  induction h with
  | stop h => exact b.weaken le_rfl h (Nat.le_add_left ..) Set.subset_union_left
  | step n a g f _ ih => rw [Nat.succ_add]; exact step n a g f (ih b)

lemma union (h : Makes w S k D) (a : Makes w S l E) : Makes w S (k+l) (D ∪ E) :=
  h.keep.trans ((a.more Set.subset_union_left).keep.sub
    (Set.union_subset_union_left _ Set.subset_union_right))

lemma bit (h : Makes w S k D) {b : σ → Bool} (e : b ∈ D) : Bit w S k b :=
  h.sub (Set.singleton_subset_iff.mpr e)

end Makes

end SumProductProof

end

