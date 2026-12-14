import LocalRenaming

/- A tile identifies local rearrangements only. The quotient remembers zeros, sizes and actual integral coefficients within each nonzero table. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)


def Tile (S : Type) := Quotient (Pack.sameSetoid S)

namespace Tile
variable {S R T : Type} {U V : Pack S}

def make (U : Pack S) : Tile S := Quotient.mk _ U

@[simp] theorem make_eq : make U = make V ↔ U.Rename V :=
  ⟨Quotient.exact,fun h => @Quotient.sound _ (Pack.sameSetoid S) U V h⟩

def read (x : Tile S) : Pack S := Quotient.out x

@[simp] theorem make_read (x : Tile S) : make x.read = x := Quotient.out_eq _

@[elab_as_elim] lemma cases {P : Tile S → Prop} (x : Tile S) (h : ∀ U, P (make U)) :
    P x := by rw [← make_read x]; exact h _

instance : One (Tile S) := ⟨make (Pack.idle S)⟩

instance : Mul (Tile S) where
  mul := Quotient.lift₂ (fun U V => make (U.pair V))
    (fun _ _ _ _ h k => make_eq.mpr (Pack.Rename.prod h k))

@[simp] lemma make_pair (U V : Pack S) : make (U.pair V) = make U * make V := rfl

@[simp] lemma make_idle (S : Type) : make (Pack.idle S) = 1 := rfl

lemma swap (x y : Tile S) : x*y = y*x := by
  refine cases x (fun U => cases y (fun V => ?_))
  exact make_eq.mpr (U.pair_swap V)

lemma idle (x : Tile S) : x*1 = x :=
  cases x fun U => make_eq.mpr U.pair_idle

instance : CommMonoid (Tile S) where
  mul_assoc x y z := cases x (fun U => cases y (fun V => cases z fun W =>
    make_eq.mpr (U.pair_assoc V W)))
  mul_one := idle
  one_mul x := (swap _ _).trans (idle x)
  mul_comm := swap

def send (f : S → R) : Tile S →* Tile R where
  toFun := Quotient.lift (fun U => make (U.send f))
    (fun _ _ h => make_eq.mpr (Pack.Rename.send h f))
  map_one' := by
    apply (make_eq (U:=(Pack.idle S).send f) (V:=Pack.idle R)).mpr
    exact ⟨Equiv.refl Unit,fun _ _ _ => ⟨fun _ => trivial,fun _ _ _ => trivial⟩,fun _ => rfl⟩
  map_mul' x y := by
    refine cases x (fun U => cases y (fun V => ?_))
    exact congrArg make (Pack.send_prod f U V)

@[simp] lemma send_make (f : S → R) (U : Pack S) : send f (make U) = make (U.send f) := rfl

@[simp] lemma send_id (x : Tile S) : send id x = x := by
  exact cases x fun U => congrArg make U.send_id

lemma send_send (f : S → R) (g : R → T) (x : Tile S) :
    send g (send f x) = send (g ∘ f) x :=
  cases x fun U => congrArg make (U.send_send f g)

end Tile


end
end Ledger
