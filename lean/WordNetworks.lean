import SquareProducts

/- Height accumulation in a dictionary of square networks. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Square
noncomputable section
open Classical
open Real (log exp)

open Dyad Menu Filter
open scoped Pointwise
variable {X Y Z K : Type} {w u v m n i j c b : ℕ}
variable {P : Board Site X} {Q : Board Site Y} {f : X → ℤ} {g : Y → ℤ} {s : Site}
    {A : Table X ℤ u v} {A' : Table Y ℤ i j} {U V : Pack Site}
variable {x y : Tile Site} {D : Finset (ℕ × Tile Site)}

lemma Has.rename (h : Has U.B U.x n c) (e : Tile.make V = Tile.make U) :
    Has V.B V.x n c := by
  obtain ⟨a,l,k⟩ := Tile.make_eq.mp e
  exact h.back (e:=a) (fun s x y z => (l s x y).mp z) k

lemma Has.zero (P : Board Site X) (n c : ℕ) : Has P 0 n c := by
  let T : Table X ℤ n 0 := fun _ _ _ => 0
  have t (s : Site) : Local P s T := fun _ _ _ _ _ => rfl
  have u : Fits T c := fun _ _ _ => by simpa [T] using (pos c).le
  exact ⟨n,0,rfl,1,by decide,by simpa using Dyad.base c,T,T,T,T,t _,t _,t _,t _,u,u,u,u,
    fun x => by simp [value,T]⟩

lemma Supported.one (c : ℕ) : Supported 1 0 c := by
  let T : Table Unit ℤ 0 0 := fun _ _ _ => 1
  have t (s : Site) : Local (Pack.idle Site).B s T := fun _ _ _ _ _ => rfl
  have u : Fits T c := fun _ _ _ => by simpa [T] using Dyad.base c
  have b : Has (Pack.idle Site).B (Pack.idle Site).x 0 c := by
    refine ⟨0,0,rfl,1,by decide,by simpa using Dyad.base c,T,T,T,T,t _,t _,t _,t _,u,u,u,u,?_⟩
    intro x
    change (↑(1:ℕ):ℤ) * 1 = _
    simp [value,T,Label]
  exact b.rename (Tile.make_read _)

lemma Supported.mul (h : Supported x n c) (k : Supported y m b) : Supported (x*y) (n+m) (c+b) := by
  have r := Has.prod h k
  change Has (x.read.pair y.read).B (x.read.pair y.read).x _ _ at r
  exact r.rename (by simp)

lemma word (hc : ∀ d ∈ D, Supported d.2 d.1 (c*d.1)) (h : Word D n x) :
    Supported x n (c*n) := by
  induction h with
  | nil => exact Supported.one _
  | step _ g ih =>
    rw [Nat.mul_add]
    exact ih.mul (hc _ g)

lemma outputs [Finite X] (hc : ∀ d ∈ D, Supported d.2 d.1 (c*d.1)) (h : Outputs D n P f) :
    Has P f n (c*n) := by
  by_cases e : f = 0
  · rw [e]
    exact Has.zero P _ _
  let U : Pack Site := ⟨X,P,f,e⟩
  have a := word hc (h e)
  exact Has.rename (V:=U) a (Tile.make_read _).symm


end
end Ledger.Square
