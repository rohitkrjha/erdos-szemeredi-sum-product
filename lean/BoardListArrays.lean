import BoardFourSites
import FindDrawing

/- An array with a list at each interior site. Only the
symbol determined by each list is copied to its outer site.
Further indices at M store the tag and the column of a probe. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
namespace ListArrays
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]
open Placement FourSites
variable {X D Y Q U W K : Type} {g t : ℝ}

abbrev Tile (X D Y : Type) := X × D × D × Y
abbrev Index (X D Y Q W U : Type) := Tile X D Y × Q × W × U

def board (g t : ℝ) (X D Y : Type) : Board Plane (Tile X D Y) :=
  quad A (L t) (M t) (T g) X D D Y

def layout (g t : ℝ) (X D Y Q W U : Type) : Board Plane (Index X D Y Q W U) :=
  (board g t X D Y).prod ((Board.atom (M t) Q).prod
    ((Board.atom (M t) W).prod (Board.atom (T g) U)))

lemma support :
    (layout g t X D Y Q W U).supp ⊆ sites g t := by
  refine (Board.supp_prod ..).trans (Set.union_subset
    (on_sites amem lmem mmem tmem) ((Board.supp_prod ..).trans ?_))
  exact Set.union_subset ((Board.supp_atom ..).trans (Set.singleton_subset_iff.mpr mmem))
    ((Board.supp_prod ..).trans (Set.union_subset
      ((Board.supp_atom ..).trans (Set.singleton_subset_iff.mpr mmem))
      ((Board.supp_atom ..).trans (Set.singleton_subset_iff.mpr tmem))))

def tile [Zero K] (x : D → X) (y : D → Y) (R : Matrix D D K) (z : Tile X D Y) : K :=
  if z.1 = x z.2.1 ∧ z.2.2.2 = y z.2.2.1 then R z.2.2.1 z.2.1 else 0

def pile [MulZeroClass K] (x : D → X) (y : D → Y)
    (R : Q → Matrix D D K) (S : Q → Matrix U W K) (z : Index X D Y Q W U) : K :=
  tile x y (R z.2.1) z.1 * S z.2.1 z.2.2.2 z.2.2.1

variable {x : D → X} {y : D → Y}

omit F in
lemma cast_tile {R : Matrix D D ℤ} [CommRing K] :
    (Int.cast ∘ tile x y R : Tile X D Y → K) = tile x y (R.map Int.cast) := by
  ext
  simp [tile]

omit F in
lemma cast_pile {R : Q → Matrix D D ℤ} {S : Q → Matrix U W ℤ} [CommRing K] :
    (Int.cast ∘ pile x y R S : Index X D Y Q W U → K) =
    pile x y (fun q => (R q).map Int.cast) (fun q => (S q).map Int.cast) := by
  funext z
  simp [pile,tile]

def baseCost (g t : ℝ) (X D Y : Type) :=
  dist A (L t) * log (Nat.card X) + log (Nat.card D) + dist (M t) (T g) * log (Nat.card Y)

def floorCost (g t : ℝ) (X D Y W : Type) :=
  baseCost g t X D Y + dist (M t) (T g) * log (Nat.card W)

lemma tile_support : (board g t X D Y).supp ⊆ sites g t :=
  on_sites amem lmem mmem tmem

end
end ListArrays
