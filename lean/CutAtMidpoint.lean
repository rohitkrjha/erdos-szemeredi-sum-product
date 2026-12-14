import CoveredAlternatives

/- Descend contextual comparisons by extending old mergers to keep the new site separate. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Covers
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
open Menu
variable {S R T : Type} {f : S → R} {g : R → S} {n m : ℕ} {x y : Tile S}
    {u v : Tile R} {A B : Menu S} {C L : Menu R}
    {D : Finset (ℕ × Tile S)} {E : Finset (ℕ × Tile R)}

variable {a b : S} {X Y Z : Menu (Option S)}

lemma send_option (f : S → R) (A : Menu S) :
    send (Option.map f) (send some A) = send some (send f A) := by
  rw [send_send,send_send]
  rfl

lemma forward (h : Covers a b X A) (f : S → R) :
    Covers (f a) (f b) (send (Option.map f) X) (send f A) := by
  intro v hv
  obtain ⟨u,p,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨x,i,j,r,t,q,g⟩ := h _ p
  refine ⟨Tile.send f x,i,j,r,t,?_,?_⟩
  · have l := Tile.send_mono (Option.map f) q
    rw [map_mul,map_mul,map_pow,map_pow,Tile.send_send,viaA,viaB,bit_send,bit_send] at l
    rw [Tile.send_send]
    exact l
  have l := g.send f
  rw [map_mul,map_pow,bit_send] at l
  exact l

theorem descend (h : Covers a b X A) (k : Compare (send some B) X) : Compare B A := by
  intro R _ _ f Y Z
  have l := k (Option.map f) (send some Y) (send some Z)
  rw [send_option,← map_mul,← send_alt] at l
  have v := ((h.forward f).mul (old _ _ Y)).alt (old _ _ Z)
  exact l.descend (backAt (f a)) (Refines.refl _) (fun {n _} => (v.power n).get)

end
end Ledger.Covers
