import ChartIndex
import BlockTests
import PrimeProjection

/- Pull a polynomial back from Witt vectors by reading the
central coordinate in each block. This intertwines the two
translations on every integer center, as a polynomial identity. -/
set_option autoImplicit false
set_option maxHeartbeats 1220000
namespace ChartChannels
noncomputable section
open Classical Finset SubsetShift WittChart ChartMaps MvPolynomial
  SignedWeights WittGrading FiniteGrading GroupGrading ChartExpansion
  BlockPolynomials BlockMaps BlockTests IntegralExpressions

variable {ι J K : Type} [DecidableEq ι] [Fintype ι] [Fintype J] [Field K]
  {p : ℕ} [Fact p.Prime] [CharP K p]

abbrev Keys (ι : Type) [Fintype ι] := Fin (Dim ι+1)
abbrev Scalars (J ι K : Type) [Fintype ι] [Field K] := PivotEnergy.Scalar J (Dim ι) K
abbrev Blocks (J ι K : Type) [Field K] := MvPolynomial (J × Slot ι) K

def theta (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (g : G ι ℤ) : Hom (Keys ι) (Slot ι) K :=
  aeval (R:=K) (fun i => (last ((integral p (R ι K) g)⁻¹ * chart p X)).coeff i)

def transfer (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (g : J → G ι ℤ) :
    Hom (J × Keys ι) (J × Slot ι) K := BlockMaps.change (theta p K ∘ g)

def target (g : J → G ι ℤ) (t : J → ℤ) := fun j => g j * middle (t j)
def moveAll (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (g : J → G ι ℤ) :=
  BlockMaps.change (expand p K ∘ g)

omit [CharP K p] in
lemma theta_X (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (g : G ι ℤ) (i : Keys ι) :
    theta p K g (X i) = (last ((integral p (R ι K) g)⁻¹ * chart p X)).coeff i :=
  aeval_X _ _

lemma read_center (p : ℕ) [Fact p.Prime] [CharP K p] (g : G ι ℤ) (t : ℤ) (i : Keys ι) :
    expand p K (g*middle t) (theta p K g (X i)) =
      (last (chart p (X : Slot ι → R ι K)) + (t:RingAt ι p (R ι K))).coeff i := by
  let φ := (expand p K (g*middle t)).toRingHom
  rw [theta_X]
  change φ _ = _
  rw [← WittTools.change_apply,← act_last,map_mul,map_inv,integral_map,act_chart]
  have hx : φ ∘ X = project
      (integral p (R ι K) g * middle (t:RingAt ι p (R ι K)) * chart p X) := by
    funext x
    simp [φ,ChartExpansion.expand,pull,integer_middle]
  rw [hx,recover,add_comm (t:RingAt ι p (R ι K))]

omit [Fintype J] in
lemma change_X {α β : Type} (u : J → Hom α β K) (i : J) (x : α) :
    BlockMaps.change u (X (i,x)) = BlockPolynomials.place K i (u i (X x)) :=
  aeval_X _ _

omit [Fintype J] [CharP K p] in
lemma at_origin (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (i : J) :
    WittTools.change p (Dim ι+1) (transfer p K (fun _ : J => (1 : G ι ℤ))).toRingHom
      (WittGrading.vars p (Dim ι+1) K i) =
      WittTools.change p (Dim ι+1) (BlockPolynomials.place K i).toRingHom
        (last (chart p (X : Slot ι → R ι K))) := by
  apply TruncatedWittVector.ext
  intro j
  rw [WittTools.change_apply,coeff_vars,WittTools.change_apply,transfer]
  change BlockMaps.change _ (X (i,j)) = _
  rw [change_X,Function.comp_apply,theta_X,map_one,inv_one,one_mul]
  rfl

omit [Fintype J] in
theorem intertwine (p : ℕ) [Fact p.Prime] [CharP K p] (g : J → G ι ℤ)
    (t : J → ℤ) (f : Scalars J ι K) :
    moveAll p K (target g t) (transfer p K g f) =
      transfer p K (fun _ : J => (1 : G ι ℤ))
        (WittEvaluation.shift (pointZ p (Dim ι) K t) f) := by
  let z := fun _ : J => (1 : G ι ℤ)
  suffices h : (moveAll p K (target g t)).toRingHom.comp (transfer p K g).toRingHom =
      (transfer p K z).toRingHom.comp (WittEvaluation.shift (pointZ p (Dim ι) K t)) from
    DFunLike.congr_fun h f
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply,WittEvaluation.shift_C,AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom]
    rw [show transfer p K g (C a) = C a from (transfer p K g).commutes a,
      show transfer p K z (C a) = C a from (transfer p K z).commutes a]
    exact (moveAll p K (target g t)).commutes a
  rintro ⟨i,j⟩
  rw [RingHom.comp_apply,RingHom.comp_apply,PrimeProjection.shift_X,
    ← WittTools.change_apply,map_add,map_intCast,at_origin]
  change BlockMaps.change _ (BlockMaps.change _ (X (i,j))) = _
  rw [change_X,BlockMaps.single,Function.comp_apply,Function.comp_apply,target,read_center,
    ← map_intCast (WittTools.change p (Dim ι+1) (BlockPolynomials.place K i).toRingHom),
    ← map_add,WittTools.change_apply]
  rfl

open ChartIndex

def cost (ι : Type) [Fintype ι] (p : ℕ) : Keys ι → ℤ := fun i => (p:ℤ)^i.val

lemma top_degree (g : G ι ℤ) (i : Keys ι) :
    Bound (deg p) ((stepCount ι:ℤ) * cost ι p i) (theta p K g (X i)) := by
  rw [theta_X]
  have hu : Wide (deg p) 1 1 (chart p (X : Slot ι → R ι K)) :=
    chart_bound le_rfl (fun i => Bound.var _ i)
  have hd := ((((at_integer p K (deg p) g).inv le_rfl).mul hu le_rfl).core_bound
    le_rfl univ).slot i
  simpa only [mul_one,card_univ,stepCount,Dim,Nat.cast_add,Nat.cast_one,
    cost,add_comm (1:ℤ), last] using hd

lemma top_order (i : Keys ι) :
    Bound (fun i => -ord p i) (-cost ι p i) (theta p K (1 : G ι ℤ) (X i)) := by
  rw [theta_X,map_one,inv_one,one_mul]
  have hu : Wide (fun i => -ord p i) (-1) 0 (chart p (X : Slot ι → R ι K)) := by
    apply chart_bound (by decide)
    intro j
    have he : GroupGrading.measure p (-1) 0 j = -ord p j := by
      cases j <;> simp [ord,GroupGrading.measure]
    rw [he]
    exact Bound.var _ j
  simpa [cost,last] using (hu.core_bound (by decide) univ).slot i

omit [Fintype J] in
lemma per_block (g : J → G ι ℤ) (j : J) {d : ℤ} {f : Scalars J ι K}
    (h : Bound (localWeight j (cost ι p)) d f) :
    Bound (localWeight j (deg p)) ((stepCount ι:ℤ) * d) (transfer p K g f) := by
  apply BlockMaps.transfer_local (w:=fun i => (stepCount ι:ℤ) * cost ι p i)
  · have hb := h.scale (Nat.cast_nonneg (α:=ℤ) (stepCount ι))
    have he : (fun i => (stepCount ι:ℤ) * localWeight j (cost ι p) i) =
        localWeight j (fun i => (stepCount ι:ℤ) * cost ι p i) := by
      funext i
      simp only [localWeight,mul_ite,mul_zero]
    rw [he] at hb
    exact hb
  exact fun i => top_degree (g j) i

omit [Fintype J] in
lemma all_orders (g : J → G ι ℤ) (t : J → ℤ) {f : Scalars J ι K} {N : ℤ}
    (h : JetBounds.High (pointZ p (Dim ι) K t) (N+1) f) (a : Blocks J ι K) :
    ZeroThrough (ord p) N (moveAll p K (target g t) (a * transfer p K g f)) := by
  rw [map_mul,intertwine]
  have ht : Bound (fun i => -totalWeight J (ord p) i) (-(N+1))
      (transfer p K (fun _ : J => (1 : G ι ℤ))
        (WittEvaluation.shift (pointZ p (Dim ι) K t) f)) := by
    apply BlockMaps.transfer _ h
    intro j i
    simpa [totalWeight,JetBounds.low,WittGrading.place,cost] using
      (top_order (K:=K) (p:=p) (ι:=ι) i)
  have ha : Bound (fun i => -totalWeight J (ord p) i) 0
      (moveAll p K (target g t) a) :=
    Bound.by_var _ (fun i => neg_nonpos.mpr (order_pos i.2 p).le)
  exact (ha.mul ht).mono (by omega)

end
end ChartChannels
