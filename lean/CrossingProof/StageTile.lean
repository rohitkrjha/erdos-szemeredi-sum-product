import CrossingProof.SecondStage
import CrossingProof.PageRecovery

/- Chapter 8. §8.7. A compressed record keeps its key separately from its panel type and record name. Each internal port color is stamped with the same key and type on both halves. -/
set_option autoImplicit false
set_option maxHeartbeats 1760000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)


abbrev lib (z : B.Stamp) := S.u.kit z.2
abbrev Cell := Σ m, (S.u.kit m).R
abbrev Tile := B.A.Key × S.Cell
abbrev Dye := Σ m, (S.u.kit m).K
abbrev Color := B.A.Key × S.Dye

instance finiteDye : Finite S.Dye := by
  let e (m) := (S.u.tiny m).finiteKey
  unfold Dye
  infer_instance

def tag (r : S.Tile) : B.Stamp := (r.1,r.2.1)
def tile (z : B.Stamp) (r : (S.lib z).R) : S.Tile := (z.1,⟨z.2,r⟩)
def paint (z : B.Stamp) (c : (S.lib z).K) : S.Color := (z.1,⟨z.2,c⟩)
def ink (c : S.Color) : B.Stamp := (c.1,c.2.1)
def both (z : B.Stamp) (d : Socket (S.lib z).K) : Socket S.Color :=
  (S.paint z d.1,S.paint z d.2)
def ports (r : S.Tile) (i : Port) : Socket S.Color :=
  S.both (S.tag r) ((S.u.kit r.2.1).sock r.2.2 i)

lemma tile_inj (z : B.Stamp) : Function.Injective (S.tile z) :=
  fun _ _ e => eq_of_heq (Sigma.mk.inj (congrArg Prod.snd e)).2

lemma paint_inj (z : B.Stamp) : Function.Injective (S.paint z) :=
  fun _ _ e => eq_of_heq (Sigma.mk.inj (congrArg Prod.snd e)).2

lemma both_inj (z : B.Stamp) : Function.Injective (S.both z) :=
  fun _ _ e => Prod.ext (S.paint_inj z (congrArg Prod.fst e)) (S.paint_inj z (congrArg Prod.snd e))

lemma tag_tile (z : B.Stamp) (r) : S.tag (S.tile z r) = z := rfl

end SumProductProof.Second.Stage

end

