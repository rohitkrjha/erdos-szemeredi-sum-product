import PriceOfSum

/- The algebraic hypotheses on the integral book follow from comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Tariff
noncomputable section
open Classical
open Real (log exp)

open Menu
open scoped Pointwise
variable {S R T X Y I J : Type} {A B : Menu S} {x y : Tile S}
    {U V : Pack S} {a b c : ℝ}

variable (p : Tariff S) [Finite X] [Finite Y]
    {P : Board S X} {Q : Board S Y} {f : X → ℤ} {g : Y → ℤ}

lemma pure_free {U : Pack S} (h : U.B.Pure U.rat) : p.cost U = 0 :=
  p.of_one (Menu.gives_just.mp (Built.pack.mp (Built.pure _ h)))

lemma one_site {U : Pack S} {s : S} (h : U.B.supp ⊆ {s}) : p.cost U = 0 := by
  apply p.pure_free
  apply Board.At.pure (s:=s)
  intro i j k
  have t : i = j := by
    apply U.B.detect
    intro z
    by_cases hz : z = s
    · exact hz.symm ▸ k
    exact U.B.outside (fun e => hz (h e)) _ _
  rw [t]

lemma val_single [Subsingleton X] [Nonempty X] (P : Board S X) : p.val P 1 = 0 := by
  rw [p.live P one_ne_zero]
  have k : p.cost (Pack.letter P (one_ne_zero : (1:X → ℤ) ≠ 0)) = 0 := by
    apply p.pure_free
    intro _ _ _
    rfl
  rw [k,WithBot.coe_zero]

def book : Book S where
  width := p.width
  positive := p.width_pos
  val := p.val
  dead := p.bottom
  live P _ h := by
    rw [p.live P h]
    exact WithBot.coe_le_coe.mpr (p.cost_pos _)
  scale P x _ hc := p.scalar P x hc
  contract k := p.contract k
  pair := p.product
  single := p.val_single
  total hd hs _ A v _ h := p.total hd hs A v h

lemma to_book (P : Board S X) (f : X → ℤ) : p.book.val P f = p.val P f := rfl
lemma book_real (U : Pack S) : p.book.real U.B U.x = p.cost U := by
  rw [Book.real,to_book,p.known]
  rfl

lemma book_equal [Fintype J] [Nonempty J] [Nonempty X] (u : J → S) :
    p.book.val (Board.shared u X) (shared J X ℤ) =
      ↑(p.book.width (Finset.univ.image u)*log (Nat.card X)) := by
  exact (p.known (Pack.diag u X)).trans (congrArg (fun a : ℝ => (a : WithBot ℝ))
    (p.diag_image u X))

end
end Ledger.Tariff
