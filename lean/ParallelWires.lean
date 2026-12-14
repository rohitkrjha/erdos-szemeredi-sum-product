import WireProduct
import WireRoots

/- A finite nonzero integral tensor with its set of indices. This
packages products whose formats vary as directions are removed. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

structure Pack (S : Type) where
  X : Type
  [finite : Finite X]
  B : Board S X
  x : X → ℤ
  live : x ≠ 0

attribute [instance] Pack.finite

namespace Pack
variable {S : Type}

def unit (s : S) : Pack S :=
  ⟨Unit, Board.atom s Unit, 1, one_ne_zero⟩

def pair (U V : Pack S) : Pack S :=
  ⟨U.X × V.X,U.B.prod V.B,tmul U.x V.x, tmul_live U.live V.live⟩

def line (s t : S) (J : Type) [Finite J] [Nonempty J] : Pack S :=
  ⟨J × J,Board.wire s t J,wire J ℤ,wire_live J⟩

def bill (H : Book S) (U : Pack S) := H.real U.B U.x

@[simp] lemma bill_unit (H : Book S) (s : S) : (unit s).bill H = 0 := by
  change (H.val (Board.atom s Unit) 1).unbotD 0 = 0
  rw [H.single]
  rfl

@[simp] lemma bill_pair (H : Book S) (U V : Pack S) :
    (U.pair V).bill H = U.bill H + V.bill H :=
  H.real_prod _ _ U.live V.live

@[simp] lemma bill_line (H : Book S) (s t : S) (J : Type) [Finite J] [Nonempty J] :
    (line s t J).bill H = H.cost s t J := rfl

lemma plain (U : Pack S) (H : Book S) (p : ℕ) (ρ : ℝ) : Plain H p ρ U.B U.x (U.bill H) :=
  Plain.initial (H.val_le_real ..) _ _

end Pack

inductive Parallel {S : Type} [AddCommGroup S] (d : S) : Pack S → Prop
  | unit (s : S) : Parallel d (Pack.unit s)
  | line {s t : S} (ht : t-s = d) (J : Type) [Finite J] [Nonempty J] :
      Parallel d (Pack.line s t J)
  | pair {U V : Pack S} (h : Parallel d U) (g : Parallel d V) :
      Parallel d (U.pair V)


end
end Ledger
