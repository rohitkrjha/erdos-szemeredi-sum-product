import RealCombinations

/- A fixed finite alphabet forces an exponential bound on every entry. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

open Dyad
variable {X Y : Type} [Finite X] [Finite Y] {P : Board S X} {Q : Board S Y}
    {f : X → ℤ} {g : Y → ℤ} {a b c d : ℕ} {r s : ℝ}

def Pack.Small (U : Pack S) (n : ℕ) := ∀ i, |(U.x i:ℝ)| ≤ box n

lemma Pack.Small.mono {U : Pack S} (h : U.Small a) (k : a ≤ b) : U.Small b :=
  fun i => (h i).trans (Dyad.mono k)

lemma Pack.Small.same {U V : Pack S} (h : U.Small a) (k : Tile.make V = Tile.make U) :
    V.Small a := by
  obtain ⟨e,_,he⟩ := Tile.make_eq.mp k
  intro i
  rw [he]
  exact h _

lemma Pack.Small.pair {U V : Pack S} (h : U.Small a) (k : V.Small b) :
    (U.pair V).Small (a+b) := by
  intro i
  change |((U.x i.1*V.x i.2:ℤ):ℝ)| ≤ _
  rw [Int.cast_mul,abs_mul,add]
  exact mul_le_mul (h _) (k _) (abs_nonneg _) (pos _).le

lemma Pack.bounded (U : Pack S) : ∃ a : ℕ, U.Small a := by
  let := Fintype.ofFinite U.X
  choose k hk using fun i => unbounded |(U.x i:ℝ)|
  exact ⟨Finset.univ.sup k,fun i => (hk i).trans (Dyad.mono (Finset.le_sup (f:=k)
    (Finset.mem_univ i)))⟩

lemma Valid.bound (hd : Valid D A) :
    ∃ C : ℕ, ∀ {n x}, Word D n x → x.read.Small (C*n) := by
  choose k hk using fun x : Tile S => x.read.bounded
  let C := D.sup (fun d => k d.2)
  refine ⟨C,fun {n x} h => ?_⟩
  induction h with
  | nil =>
    have u : (Pack.idle S).Small (C*0) := by
      intro i
      change |((1:ℤ):ℝ)| ≤ _
      simp
    exact u.same (Tile.make_read _)
  | @step m n x y _ l ih =>
    have hy : k y ≤ C := Finset.le_sup (f:=fun d => k d.2) l
    rw [Nat.mul_add]
    exact (ih.pair ((hk y).mono (hy.trans (Nat.le_mul_of_pos_right _ (hd _ l).1)))).same
      (by simp)

lemma Valid.output_bound (hd : Valid D A) :
    ∃ C : ℕ, ∀ {n : ℕ} {X : Type} [Finite X] {P : Board S X} {f : X → ℤ},
      Outputs D n P f → ∀ j, |(f j:ℝ)| ≤ box (C*n) := by
  obtain ⟨C,h⟩ := hd.bound
  refine ⟨C,?_⟩
  intro n X _ P f q j
  by_cases e : f = 0
  · simpa [e] using (pos (C*n)).le
  let U : Pack S := ⟨X,P,f,e⟩
  exact ((h (q e)).same (V:=U) (Tile.make_read _).symm) j

end
end Ledger
