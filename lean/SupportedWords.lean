import TariffMovement

/- An array carried by a subset of sites has only factors carried by that same subset. -/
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

lemma Board.map_same {X : Type} {f h : S → R} {P : Board S X}
    (e : ∀ i ∈ P.supp, f i = h i) : P.map f = P.map h := by
  ext t x y
  refine ⟨fun k s hs => ?_,fun k s hs => ?_⟩
  · by_cases u : s ∈ P.supp
    · exact k s ((e s u).trans hs)
    exact P.outside u _ _
  by_cases u : s ∈ P.supp
  · exact k s ((e s u).symm.trans hs)
  exact P.outside u _ _

lemma Pack.Rename.support {U V : Pack R} (h : U.Rename V) : U.B.supp ⊆ V.B.supp := by
  obtain ⟨e,k,_⟩ := h
  rintro s ⟨x,y,t⟩
  exact ⟨e x,e y,fun a => t ((k _ _ _).mpr a)⟩

namespace Tile
def Inside (f : S → R) (u : Tile R) := u.read.B.supp ⊆ Set.range f

lemma inside_make {U : Pack R} : Inside f (make U) ↔ U.B.supp ⊆ Set.range f := by
  have e := make_eq.mp (make_read (make U))
  exact ⟨fun h => e.symm.support.trans h,fun h => e.support.trans h⟩

lemma inside (f : S → R) (x : Tile S) : Inside f (send f x) := by
  refine cases x (fun U => inside_make.mpr ?_)
  rintro s ⟨x,y,h⟩
  exact Classical.byContradiction fun e => h fun k hk => (e ⟨k,hk⟩).elim

lemma Inside.parts (h : Inside f (u*v)) : Inside f u ∧ Inside f v := by
  have k : (u.read.pair v.read).B.supp ⊆ Set.range f :=
    (inside_make (f:=f)).mp (by simpa using h)
  constructor
  · rintro s ⟨x,y,g⟩
    let z := Classical.arbitrary v.read.X
    exact k ⟨(x,z),(y,z),fun e => g e.1⟩
  rintro s ⟨x,y,g⟩
  let z := Classical.arbitrary u.read.X
  exact k ⟨(z,x),(z,y),fun e => g e.2⟩

lemma retrace (e : Function.LeftInverse g f) (x : Tile S) : send g (send f x) = x := by
  rw [send_send,show g ∘ f = id from funext e,send_id]

lemma Inside.restore (h : Inside f u) (e : Function.LeftInverse g f) :
    send f (send g u) = u := by
  rw [send_send]
  have b : u.read.B.map (f ∘ g) = u.read.B.map id := Board.map_same (by
    intro r hr
    obtain ⟨s,rfl⟩ := h hr
    exact congrArg f (e s))
  have a : u.read.send (f ∘ g) = u.read.send id := by simp only [Pack.send,b]
  have t := congrArg make a
  rw [← send_make,← send_make,make_read,send_id] at t
  exact t

end Tile

end
end Ledger
