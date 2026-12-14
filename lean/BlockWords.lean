import BlockSupply

/- A dictionary records a finite list of possible output blocks and the number of supply letters used for each one. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

def Valid (D : Finset (ℕ × Tile S)) (A : Menu S) :=
  ∀ d ∈ D, 0 < d.1 ∧ Menu.Gives (A^d.1) d.2

inductive Word (D : Finset (ℕ × Tile S)) : ℕ → Tile S → Prop where
  | nil : Word D 0 1
  | step {m n : ℕ} {x y : Tile S} : Word D m x → (n,y) ∈ D → Word D (m+n) (x*y)

lemma Valid.reduce (h : Valid D A) (e : E ⊆ D) : Valid E A :=
  fun _ k => h _ (e k)

lemma Valid.up (h : Valid D A) (e : Menu.Refines A B) : Valid D B :=
  fun d k => ⟨(h d k).1, ((h _ k).2).up (e.pow _)⟩

lemma Valid.union (h : Valid D A) (g : Valid E A) : Valid (D ∪ E) A :=
  fun d k => (Finset.mem_union.mp k).elim (h d) (g d)

namespace Word

lemma atom (d : ℕ × Tile S) (hd : d ∈ D) : Word D d.1 d.2 := by
  simpa using (Word.nil.step (n:=d.1) (y:=d.2) hd)

lemma take (h : (n,x) ∈ D) : Word D n x := atom _ h

lemma mono (h : Word D n x) (e : D ⊆ E) : Word E n x := by
  induction h with
  | nil => exact nil
  | step _ k ih => exact ih.step (e k)

lemma join (h : Word D m x) (g : Word D n y) : Word D (m+n) (x*y) := by
  induction g with
  | nil => simpa
  | step _ k ih => simpa only [mul_assoc,add_assoc] using ih.step k

lemma power (h : Word D n x) (k : ℕ) : Word D (k*n) (x^k) := by
  induction k with
  | zero => simpa using (nil (D:=D))
  | succ k ih => simpa only [Nat.succ_mul,pow_succ] using ih.join h

lemma included (h : Word D n x) (k : ∀ d ∈ D, Word E d.1 d.2) : Word E n x := by
  induction h with
  | nil => exact nil
  | step _ g ih => exact ih.join (k _ g)

lemma given (h : Word D n x) (hd : Valid D A) : Menu.Gives (A^n) x := by
  induction h with
  | nil => exact Menu.Gives.minimum _
  | step _ k ih => rw [pow_add]; exact ih.mul (hd _ k).2

lemma empty (h : Word ∅ n x) : n = 0 ∧ x = 1 := by
  cases h with
  | nil => exact ⟨rfl,rfl⟩
  | step _ k => exact (Finset.notMem_empty _ k).elim

lemma zero (h : Word D 0 x) (hd : Valid D A) : x = 1 := by
  generalize he : 0 = n at h
  cases h with
  | nil => rfl
  | @step m n _ _ _ k =>
    have hp : 0 < n := (hd _ k).1
    omega

lemma extract {d : ℕ × Tile S} (h : Word (insert d D) n x) :
    ∃ (a b : ℕ) (y : Tile S), n = a*d.1+b ∧ x = d.2^a*y ∧ Word D b y := by
  induction h with
  | nil => exact ⟨0,0,1,by simp,by simp,nil⟩
  | @step m i u v _ hi ih =>
    obtain ⟨a,b,y,rfl,rfl,hy⟩ := ih
    rcases Finset.mem_insert.mp hi with l|l
    · subst d
      exact ⟨a+1,b,y,by simp;ring,by simp [pow_succ];ac_rfl,hy⟩
    exact ⟨a,b+i,y*v,by rw [add_assoc],by rw [mul_assoc],hy.step l⟩

end Word


end
end Ledger
