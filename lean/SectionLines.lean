import ChartSections
import CartierLines

/- Factor a coefficient functional through the finite jet at a
center. Its extension along a translated line then satisfies the
hypotheses of the integer interpolation estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1140000
namespace SectionLines
noncomputable section
open Classical Finset SubsetShift WittTools WittChart ChartMaps MvPolynomial
  SignedWeights GroupGrading ChartExpansion ChartSections PolynomialVectors
open Finsupp (weight)

variable {ι K : Type} [DecidableEq ι] [Fintype ι] [Field K]
  {p : ℕ} [Fact p.Prime] [CharP K p] {B V U : Finset (Ex ι)}
  {r b d : ℕ}

omit [Fintype ι] [DecidableEq ι] in
lemma functional (L : R ι K →ₗ[K] K)
    (h : ∀ y ∉ B, L (term K y) = 0) (f : R ι K) :
    L f = ∑ y : ↥B, L (term K y.val) * f.coeff y.val := by
  conv_lhs => rw [← support_sum_monomial_coeff f,map_sum]
  have he (x : Ex ι) : L (monomial x (f.coeff x)) = L (term K x) * f.coeff x := by
    rw [mul_comm,← smul_eq_mul,← map_smul]
    congr 1
    ext z
    simp [term,coeff_monomial,mul_ite]
  simp_rw [he]
  let g := fun x => L (term K x) * f.coeff x
  calc
    _ = ∑ x ∈ f.support ∪ B, g x := by
      apply sum_subset subset_union_left
      intro i _ hi
      simp [notMem_support_iff.mp hi]
    _ = ∑ x ∈ B, g x := by
      symm
      apply sum_subset subset_union_right
      intro i _ hi
      simp [g,h i hi]
    _ = _ := (sum_attach B g).symm

def functionalAt (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (e : Option ι) (t : ℤ)
    (x : Ex ι) (j : ℕ) : R ι K →ₗ[K] K :=
  (MvPolynomial.lcoeff K (x.sumElim (Finsupp.single () j))).comp
    (aeval (R:=K) (replacement p K e t)).toLinearMap

omit [CharP K p] in
lemma apply_at (p : ℕ) [Fact p.Prime] (e : Option ι) (t : ℤ) (x : Ex ι) (j : ℕ) (f : R ι K) :
    functionalAt p K e t x j f =
      (AuxiliaryVariable.read (aeval (replacement p K e t) f) x).coeff j := by
  rw [AuxiliaryVariable.coeff]
  rfl

def Through (p r : ℕ) (B : Finset (Ex ι)) :=
  ∀ x, weight (ord p) x ≤ (r:ℤ) → x ∈ B

lemma ignored (K : Type) [Field K] [CharP K p] (hB : Through p r B)
    (e : Option ι) (t : ℤ) (x : Ex ι) (j : ℕ) (hj : weight (ord p) x + j ≤ (r:ℤ)) :
    ∀ y ∉ B, functionalAt p K e t x j (term K y) = 0 := by
  intro y hy
  rw [apply_at]
  apply ChartExpansion.high _ _ _ _ (atom (fun i => -ord p i) y 1)
  have he : weight (fun i => -ord p i) y = -weight (ord p) y := by
    simpa using stat_mul (ord p) y (-1)
  have := mt (hB y) hy
  omega

def vector (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (V : Finset (Ex ι))
    (g : G ι ℤ) (e : Option ι) (x : Ex ι) :=
  fun v : ↥V => AuxiliaryVariable.read (withVar p K g e (term K v.val)) x

lemma inside (K : Type) [Field K] [CharP K p] (h : B ⊆ V) (hB : Through p r B)
    (g : G ι ℤ) (e : Option ι) (t : ℤ) (x : Ex ι) (j : ℕ) (hj : weight (ord p) x + j ≤ (r:ℤ)) :
    atWord (t:K) j (vector p K V g e x) ∈ LinearMap.range (family p K h (g*move e t)) := by
  let z := integral p K (g*move e t)
  let b := fun y : ↥B => functionalAt p K e t x j (term K y.val)
  suffices he : atWord (t:K) j (vector p K V g e x) = raw z B V b by
    rw [he]
    exact raw_inside z h b
  funext v
  rw [atWord,vector,← AuxiliaryVariable.shift_read,shifted,← apply_at]
  rw [functional _ (ignored K hB e t x j hj),expand_as]
  change _ = (∑ y : ↥B, b y • col z V y) v
  rw [Finset.sum_apply]
  rfl

def MaxDegree (p d : ℕ) (V : Finset (Ex ι)) :=
  ∀ v ∈ V, weight (deg p) v ≤ ((d*p^Dim ι:ℕ):ℤ)
def Margin (p r b : ℕ) (U : Finset (Ex ι)) :=
  ∀ x ∈ U, weight (ord p) x + ((b*p^Dim ι:ℕ):ℤ) ≤ (r:ℤ)

theorem extension (K : Type) [Field K] [CharP K p] (h : B ⊆ V) (hB : Through p r B)
    (hV : MaxDegree p d V) (hu : U ⊆ V) (hU : Margin p r b U) (g : G ι ℤ) (e : Option ι) :
    ∃ w : ℤ → ↥U → ↥V → Polynomial K,
      (∀ i a v, (w i a v).natDegree ≤ d) ∧
      (∀ i : ℤ, LinearIndependent K (fun a => atWord (i:K) 0 (w i a))) ∧
      (∀ i a (t : ℤ) j, j < b →
        atWord (t:K) j (w i a) ∈ LinearMap.range (family p K h (g*move e t))) := by
  have hv (x : ↥U) (v : ↥V) : (vector p K V g e x v).natDegree ≤ d*p^Dim ι :=
    line_degree g e ((atom (deg p) v.val (1:K)).mono (hV v v.property)) _
  choose w hd he hi using fun (i : ℤ) (x : ↥U) => CartierLines.compress p (Dim ι) i
    (vector p K V g e x) (hv x)
  refine ⟨w,hd,?_,?_⟩
  · intro i
    have hs (x : ↥U) : atWord (i:K) 0 (w i x) =
        col (integral p K g * move e (root ι p (i:K))) V x.val := by
      rw [he]
      funext v
      exact ChartExpansion.at_zero _ _ _ _ _
    simp_rw [hs]
    exact ChartSections.free _ hu
  intro i x t j hj
  apply hi i x t _ b _ _ hj
  intro k hk
  exact inside K h hB g e t x k (by have := hU x x.property; omega)

lemma regular (K : Type) [Field K] [CharP K p] {m : ℕ} (hm : m < p) (b : ℕ) :
    (JetTranslation.factor m b:K) ≠ 0 := by
  rw [JetTranslation.factor,Int.cast_pow,Int.cast_natCast]
  apply pow_ne_zero
  rw [Ne,CharP.cast_eq_zero_iff K p, (Fact.out : p.Prime).dvd_factorial]
  exact not_le.mpr hm

theorem smooth (K : Type) [Field K] [CharP K p] {q c C : ℕ}
    (h : B ⊆ V) (hB : Through p r B)
    (hV : MaxDegree p (c*q) V) (hp : c*q^2 < p)
    (hm : ∀ z, 0 < z → C ≤ z → z ∣ q → ∃ U ⊆ V,
      (B.card - U.card)*z ≤ C*B.card ∧ Margin p r (q/z) U) :
    SmoothSections.Smooth q c C (family p K h) := by
  refine ⟨⟨projectTo K h,fun g => sections (integral p K g) h⟩,
    fun _ hl b => regular K (hl.trans_lt hp) b,?_⟩
  intro z hz hC hd g e
  obtain ⟨U,hu,hs,hU⟩ := hm z hz hC hd
  exact ⟨↥U,inferInstance,by simpa only [Fintype.card_coe] using hs,
    extension K h hB hV hu hU g e⟩

end
end SectionLines
