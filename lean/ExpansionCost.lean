import ExpansionRules

/- A bound on the number of ordinary restrictions needed to realize one choice. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Menu
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R X Y I J : Type} {P : Board S X} {Q : Board S Y}
    {f : X → ℚ} {g : Y → ℚ} {A B C D : Menu S} {x y : Tile S} {r s : ℝ}

def Pieces (A B : Menu S) (r : ℝ) :=
  ∀ U : Pack S, Tile.make U ∈ A.val → Expansion B U.B U.rat r

namespace Pieces

lemma get {U : Pack S} (h : Pieces A B r) (k : Gives A (Tile.make U)) :
    Expansion B U.B U.rat r := by
  obtain ⟨y,ky,hy⟩ := k
  have e : U.Takes y.read := Tile.make_le.mp (by simpa using hy)
  exact (h y.read (by simpa using ky)).post e

lemma choice {U : Pack S} (h : Expansion B U.B U.rat r) :
    Pieces (just (Tile.make U)) B r := by
  intro V hv
  have k := Finset.mem_singleton.mp hv
  exact h.post (Tile.make_le.mp (le_of_eq k))

lemma basic (h : Refines A B) (hr : 1 ≤ r) : Pieces A B r :=
  fun _ k => Expansion.single (Built.pack.mpr (h _ k)) hr

lemma id (A : Menu S) : Pieces A A 1 := basic (Refines.refl A) le_rfl

lemma up (h : Pieces A B r) (k : Refines B C) : Pieces A C r :=
  fun _ g => (h _ g).up k

lemma bigger (h : Pieces A B r) (hr : r ≤ s) : Pieces A B s :=
  fun _ g => (h _ g).bigger hr

lemma send (h : Pieces A B r) (φ : S → R) :
    Pieces (Menu.send φ A) (Menu.send φ B) r := by
  intro W hw
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hw
  have e : W.Takes (z.read.send φ) := Tile.make_le.mp (by
    change Tile.make W ≤ Tile.send φ (Tile.make z.read)
    rw [Tile.make_read,he])
  exact ((h z.read (by simpa using hz)).send φ).post e

lemma mul (h : Pieces A B r) (k : Pieces C D s) :
    Pieces (A*C) (B*D) (r*s) := by
  intro W hw
  obtain ⟨u,hu,v,hv,e⟩ := mem_mul.mp hw
  have a := (h u.read (by simpa using hu)).mul (k v.read (by simpa using hv))
  have t : W.Takes (u.read.pair v.read) := Tile.make_le.mp (by
    rw [Tile.make_pair,Tile.make_read,Tile.make_read,e])
  unfold Pack.Takes at t
  rw [Pack.rat_pair] at t
  exact a.post t

lemma power (h : Pieces A B r) (n : ℕ) : Pieces (A^n) (B^n) (r^n) := by
  induction n with
  | zero => simpa only [pow_zero] using id (1 : Menu S)
  | succ n ih => simpa only [pow_succ] using ih.mul h

lemma alt (h : Pieces A C r) (k : Pieces B C r) : Pieces (Menu.alt A B) C r :=
  fun U hx => (Finset.mem_union.mp hx).elim (h U) (k U)

lemma diag [Finite J] [Nonempty J] [Finite X] [Nonempty X] (u : J → S) :
    Pieces (just (Tile.diag u X)) 1 (Nat.card X) := by
  apply choice (U:=Pack.diag u X)
  rw [Pack.diag_rat]
  exact Expansion.diag u _

end Pieces

end
end Ledger.Menu
