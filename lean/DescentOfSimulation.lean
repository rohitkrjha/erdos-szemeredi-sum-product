import SupportedWords
import SendAlphabet

/- Descent through a split injection when each output block on the old sites has an old realization. -/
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

def returns (f : S → R) (g : R → S) (E : Finset (ℕ × Tile R)) :=
  sent g (E.filter fun d => Tile.Inside f d.2)

lemma Valid.returns (hd : Valid E C) (e : Function.LeftInverse g f)
    (k : ∀ {n : ℕ} {x : Tile S}, Gives (C^n) (Tile.send f x) → Gives (B^n) x) :
    Valid (Ledger.returns f g E) B := by
  intro d h
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨l,i⟩ := Finset.mem_filter.mp hz
  exact ⟨(hd _ l).1,k (by rw [i.restore e];exact (hd _ l).2)⟩

lemma Word.filter_supported (h : Word E n u) (k : Tile.Inside f u) :
    Word (E.filter (fun d => Tile.Inside f d.2)) n u := by
  induction h with
  | nil => exact nil
  | step _ ht ih =>
    exact (ih k.parts.1).step (Finset.mem_filter.mpr ⟨ht,k.parts.2⟩)

lemma Word.returned (h : Word E n (Tile.send f x)) (e : Function.LeftInverse g f) :
    Word (returns f g E) n x := by
  have t := (h.filter_supported (Tile.inside ..)).send g
  rw [Tile.retrace e] at t
  exact t

theorem Sim.descend (h : Sim C L) (e : Function.LeftInverse g f)
    (k : Refines (Menu.send f A) C)
    (t : ∀ {n : ℕ} {x : Tile S}, Gives (L^n) (Tile.send f x) → Gives (B^n) x) :
    Sim A B := by
  intro D hd ε he a
  obtain ⟨E,hE,b,hb⟩ := h _ ((hd.send f).up k) _ he a
  refine ⟨_,hE.returns e t,b,?_⟩
  filter_upwards [hb] with n hn
  refine run_of_packs (Real.one_le_exp (by positivity)) (fun U hu => ?_)
  have w : Outputs (sent f D) n (U.send f).B (U.send f).x := outputs_pack.mpr (hu.send f)
  exact Approx.unsend (U:=U) (f:=f) (hn _ _ _ w) (fun _ hw => hw.returned e)

end
end Ledger
