import FiniteRetraction

/- Reducing arbitrary site sets to finite ones does not lose any target blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
open Menu
variable {S R T : Type} {f : S → R} {g : R → S} {n m : ℕ} {x y : Tile S}
    {u v : Tile R} {A B : Menu S} {C L : Menu R}
    {D : Finset (ℕ × Tile S)} {E : Finset (ℕ × Tile R)}

open Filter

lemma Approx.restricted {U : Pack S} {a b : ℕ} {r : ℝ}
    (h : Approx E n (U.send f).B (U.send f).x a b r)
    (k : Tile.Inside g (Tile.make U)) (e : Function.LeftInverse f g) :
    Approx (sent g E) n U.B U.x a b r := by
  obtain ⟨I,F,p,v,hi,hu,hv,hz⟩ := h
  refine ⟨I,F,p,v,hi,hu,?_,hz⟩
  intro i h
  let W : Pack S := ⟨U.X,U.B,v i,h⟩
  have a : Word E n (Tile.send f (Tile.make W)) := hv i h
  have b : Tile.Inside g (Tile.make W) := Tile.inside_make.mpr ((Tile.inside_make (U:=U)).mp k)
  have t := a.send g
  rw [b.restore e] at t
  exact t

theorem Menu.Compare.everywhere [Nonempty S] (h : Compare A B) : Sim A B := by
  intro D hd ε he a
  obtain ⟨R,_,_,f,g,b,k,l⟩ := enclose D B
  have q : Sim (Menu.send f A) (Menu.send f B) := Compare.sim (Compare.send h f)
  obtain ⟨E,hE,m,u⟩ := q _ (hd.send f) _ he a
  have d := hE.send g
  rw [l] at d
  refine ⟨_,d,m,?_⟩
  filter_upwards [u] with n hn
  refine run_of_packs (Real.one_le_exp (by positivity)) fun U hU => ?_
  have j : Outputs (sent f D) n (U.send f).B (U.send f).x := outputs_pack.mpr (hU.send f)
  exact Approx.restricted (U:=U) (f:=f) (hn _ _ _ j) (hU.enclosed k b) b


end
end Ledger
