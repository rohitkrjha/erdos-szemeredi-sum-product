import BoardWireBudget
import BoardFourSites
import FindDrawing
import SymbolCost

/- Use the horizontal expansion on one diameter and the
vertical expansion on the other, at a single residue prime. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace CornerBound
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]
open FourSites Placement SymbolCost SeparationCost

variable {J I D B V : Type} [Fintype J] [Fintype I] [Fintype D] [Fintype B] [Fintype V]
    {t W a b : ℝ} {g : ℝ} {S : Finset Plane} {p e : ℕ} [Fact p.Prime]

abbrev Box (J I D B V : Type) := (J → D) × (I × (J → D)) × (J → B) × (J → V)

def corners (t : ℝ) (J I D B V : Type) : Board Plane (Box J I D B V) :=
  quad (L t) (M t) (L 0) (M 0) _ _ _ _

def pack {K : Type} (Q : (J → D × B) → I × (J → D × V) → K)
    (z : Box J I D B V) : K :=
  Q (pair z.1 z.2.2.1) (z.2.1.1,pair z.2.1.2 z.2.2.2)

lemma axis (ht : 0 ≤ t) : dist (M 0) (M (2*t)) = 2*t := by
  rw [M,M,vert,zero_sub,abs_neg,abs_of_nonneg (by positivity)]

lemma walk :
    Walk (pads g t) 3
      (quad A (M 0) A (M 0) (J → D) (I × (J → D)) (J → B) (J → V))
      (quad (M (2*t)) (M (2*t)) (M 0) (M 0) _ _ _ _)
      (corners t J I D B V) := by
  have h1 : center A (M (2*t)) = L t := by unfold center A M L pt; module
  have h2 : center (M 0) (M (2*t)) = M t := by unfold center M pt; module
  have h3 : center A (M 0) = L 0 := by unfold center A M L pt; module
  have h : (Board.atom (M 0) (J → V)).supp ⊆ pads g t :=
    (Board.supp_atom ..).trans (Set.singleton_subset_iff.mpr mflat)
  have w := (((Walk.fixed h).push (I:=J → B) apad mflat (h3.symm ▸ lflat)).push (I:=I × (J → D)) mflat mtop (h2.symm ▸ mpad)).push (I:=J → D) apad mtop (h1.symm ▸ lpad)
  rw [h1,h2,h3] at w
  exact w

variable {Q : (J → D × B) → I × (J → D × V) → ZMod p}

lemma on_row (h : Bound a Q) :
    Fits p W e S (quad A (M 0) A (M 0) _ _ _ _) (pack Q) (2*a) := by
  rw [← AM₀]
  refine WireBudget.matrix
    (f:=fun z : Box J I D B V => pair z.1 z.2.2.1)
    (g:=fun z : Box J I D B V => (z.2.1.1,pair z.2.1.2 z.2.2.2)) ?_ ?_ h
  · intro x y e
    exact congrArg₂ pair (e.1 rfl) (e.2.2.1 rfl)
  · intro x y e
    dsimp only
    rw [e.2.1 rfl,e.2.2.2 rfl]

lemma on_col (ht : 0 ≤ t) (h : Bound b (upright Q)) :
    Fits p W e {M 0,M (2*t)} (quad (M (2*t)) (M (2*t)) (M 0) (M 0) _ _ _ _) (pack Q) (2*t*b) := by
  rw [← show dist (M 0) (M (2*t)) * b = 2*t*b by rw [axis ht]]
  refine WireBudget.matrix
    (f:=fun z : Box J I D B V => z.2.2)
    (g:=fun z : Box J I D B V => (z.2.1.1,z.1,z.2.1.2)) ?_ ?_ h
  · exact fun _ _ e => Prod.ext (e.2.2.1 rfl) (e.2.2.2 rfl)
  · intro x y e
    dsimp only
    rw [e.1 rfl,e.2.1 rfl]

theorem both (ht : 0 ≤ t) (hw : 2*t ≤ W) (hn : Nat.card (Box J I D B V) ≤ p^e)
    (ha : Bound a Q) (hb : Bound b (upright Q)) (hb' : 0 ≤ b) :
    Fits p W e (pads g t) (corners t J I D B V) (pack Q) (a + t*(b+log 2)) := by
  let S : Finset Plane := {M 0,M (2*t)}
  have h1 := on_row (W:=W) (e:=e) (S:=pads g t) ha
  have h2 := on_col (W:=W) (e:=e) ht hb
  have hl : (quad (M (2*t)) (M (2*t)) (M 0) (M 0)
      (J → D) (I × (J → D)) (J → B) (J → V)).supp ⊆ S :=
    on_sites (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  have hm : S ⊆ pads g t := by
    intro x hx
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> simp
  have he : charges.width S = 2*t := by unfold S;rw [ready.pair,axis ht]
  have hr := Lift.midpoint ready.geom walk h1 h2 (withinSet.more hm)
    (Finset.insert_nonempty ..) hl (withinSet.inside S) (he.trans_le hw) hn (by positivity)
  rw [Book.toll,he] at hr
  exact hr.mono (le_of_eq (by ring))

end
end CornerBound
