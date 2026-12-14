import IntegralTiles
import RationalTables

/- The ordinary order on single tiles is rational restriction. It has no asymptotic conditions. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Tile
noncomputable section
open Classical
open Real (log exp)


variable {S R : Type} {U V : Pack S} {x y z w : Tile S}

def order : Tile S → Tile S → Prop :=
  Quotient.lift₂ Pack.Takes (fun _ _ _ _ h k => propext
    ⟨fun l => (Pack.Rename.take (Pack.Rename.symm h)).trans
      (l.trans (Pack.Rename.take k)), fun l =>
      (Pack.Rename.take h).trans (l.trans (Pack.Rename.take (Pack.Rename.symm k)))⟩)

instance : Preorder (Tile S) where
  le := order
  le_refl a := cases a (fun U => Pack.Takes.refl U)
  le_trans a b c := cases a (fun U => cases b (fun V => cases c (fun W =>
    fun h k => Pack.Takes.trans (U:=U) (V:=V) (W:=W) h k)))

@[simp] lemma make_le : make U ≤ make V ↔ U.Takes V := Iff.rfl

lemma pair_mono (a : x ≤ y) (b : z ≤ w) : x*z ≤ y*w := by
  revert a b
  refine cases x (fun U => cases y (fun V => cases z (fun W => cases w (fun L => ?_))))
  exact fun a b => Pack.Takes.prod (U:=U) (V:=V) (W:=W) (Y:=L) a b

lemma scalar (x : Tile S) : 1 ≤ x :=
  cases x fun U => Pack.Takes.atom U

lemma enlarge (x y : Tile S) : x ≤ x*y := by
  simpa using pair_mono (le_refl x) (scalar y)

lemma send_mono (f : S → R) (a : x ≤ y) : send f x ≤ send f y := by
  revert a
  exact cases x fun U => cases y fun V => fun h =>
    Pack.Takes.forward (U:=U) (V:=V) h f

lemma send_le {f : S → R} (hf : Function.Injective f) :
    send f x ≤ send f y ↔ x ≤ y := by
  refine ⟨?_,send_mono f⟩
  exact cases x fun U => cases y fun V => fun h =>
    Pack.Takes.reflect (U:=U) (V:=V) hf h

lemma power_mono (h : x ≤ y) (n : ℕ) : x^n ≤ y^n := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [pow_succ] using pair_mono ih h


end
end Ledger.Tile
