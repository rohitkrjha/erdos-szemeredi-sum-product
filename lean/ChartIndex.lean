import SectionLines
import JetBall

/- Choosing the two monomial sets for a smooth section family.
The aspect bound is independent of the residue characteristic. -/
set_option autoImplicit false
set_option maxHeartbeats 1010000
namespace ChartIndex
noncomputable section
open Classical Finset SubsetShift WittTools WittChart ChartMaps MvPolynomial
  SignedWeights GroupGrading ChartExpansion ChartSections SectionLines JetBall
open Finsupp (weight)

variable {ι K : Type} [DecidableEq ι] [Fintype ι] [Field K]
  {p : ℕ} [Fact p.Prime] [CharP K p] {r q d c a n z : ℕ}
  {x : Ex ι}

def pos : Slot ι → ℕ := Sum.elim (fun _ => 0) (fun j => j.2.val)
def width (p : ℕ) (i : Slot ι) := p ^ pos i
def scale (p : ℕ) (i : Slot ι) := p ^ (Dim ι - pos i)

def small (ι : Type) [DecidableEq ι] [Fintype ι] (p r : ℕ) : Finset (Ex ι) :=
  ball (width p) (scale p) (p^Dim ι) r

def large (ι : Type) [DecidableEq ι] [Fintype ι] (p d : ℕ) : Finset (Ex ι) :=
  (small ι p d).filter (fun x => weight (deg p) x ≤ ((d*p^Dim ι:ℕ):ℤ))

def stepCount (ι : Type) [Fintype ι] := Dim ι + 1
def slots (ι : Type) [DecidableEq ι] [Fintype ι] := Fintype.card (Slot ι)

omit [DecidableEq ι] in
lemma position (i : Slot ι) : pos i ≤ Dim ι := by
  rcases i with j|⟨I,l⟩
  · exact Nat.zero_le _
  exact (Nat.le_of_lt_succ l.isLt).trans (card_le_univ I)

omit [DecidableEq ι] in
lemma scales (ι : Type) [Fintype ι] (p : ℕ) [Fact p.Prime] :
    Scales (width p : Slot ι → ℕ) (scale p) (p^Dim ι) := by
  refine ⟨pow_pos (Fact.out : p.Prime).pos _,?_⟩
  intro i
  rw [width,scale,← pow_add,Nat.add_sub_of_le (position i)]

omit [Fact p.Prime] [DecidableEq ι] [Fintype ι] in
lemma ord_cast (p : ℕ) (x : Ex ι) : weight (ord p) x = ((weight (width p) x:ℕ):ℤ) := by
  rw [← stat_nat]
  have he : (ord p : Slot ι → ℤ) = fun i => (width p i:ℤ) := by
    funext i
    cases i <;> simp [width,pos,ord,GroupGrading.measure]
  rw [he]

omit [DecidableEq ι] [Fact p.Prime] in
lemma limits (p : ℕ) (i : Slot ι) :
    ord p i ≤ deg p i ∧ deg p i ≤ (stepCount ι:ℤ)*ord p i := by
  rcases i with j|⟨I,l⟩
  · simp [ord,deg,GroupGrading.measure,stepCount]
  simp only [ord,deg,GroupGrading.measure,Sum.elim_inr,mul_zero,add_zero,one_mul,mul_one]
  constructor
  · exact le_mul_of_one_le_left (by positivity) (by simp)
  exact mul_le_mul_of_nonneg_right (by
    have hl : I.card ≤ Dim ι := card_le_univ _
    unfold stepCount; omega) (by positivity)

omit [DecidableEq ι] [Fact p.Prime] in
lemma measured (p : ℕ) (x : Ex ι) :
    weight (ord p) x ≤ weight (deg p) x ∧
    weight (deg p) x ≤ (stepCount ι:ℤ) * weight (ord p) x := by
  rw [← stat_mul]
  simp only [Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul]
  exact ⟨sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (limits p i).1 (by positivity)),
    sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (limits p i).2 (by positivity))⟩

lemma mem_small :
    x ∈ small ι p r ↔ weight (ord p) x ≤ ((r*p^Dim ι:ℕ):ℤ) := by
  rw [small,member (scales ι p),ord_cast,Nat.cast_le]

lemma mem_large :
    x ∈ large ι p d ↔ weight (deg p) x ≤ ((d*p^Dim ι:ℕ):ℤ) := by
  rw [large,mem_filter,mem_small,and_iff_right_of_imp]
  exact fun h => (measured p x).1.trans h

lemma included (h : stepCount ι*r ≤ d) : small ι p r ⊆ large ι p d := by
  intro x hx
  apply mem_large.mpr
  refine (measured p x).2.trans ?_
  have hh := mul_le_mul_of_nonneg_left (mem_small.mp hx) (Nat.cast_nonneg (α:=ℤ) (stepCount ι))
  refine hh.trans ?_
  exact_mod_cast show stepCount ι * (r*p^Dim ι) ≤ d*p^Dim ι from
    (mul_assoc ..).ge.trans (Nat.mul_le_mul_right _ h)

lemma small_pos (ι : Type) [Fintype ι] [DecidableEq ι] (p r : ℕ) [Fact p.Prime] :
    0 < (small ι p r).card := JetBall.positive (scales ι p) _

lemma large_le (ι : Type) [Fintype ι] [DecidableEq ι] (p d : ℕ) [Fact p.Prime] :
    (large ι p d).card ≤ ((d+1)*p^Dim ι)^slots ι :=
  (card_filter_le _ _).trans (JetBall.bounded (scales ι p) _)

def aspect (ι : Type) [DecidableEq ι] [Fintype ι] (a c : ℕ) := (c*a+1)^slots ι

lemma compare (hn : 0 < n) (hq : q = a*n) :
    (large ι p (c*q)).card ≤ aspect ι a c * (small ι p (slots ι*n)).card := by
  refine (card_filter_le _ _).trans ?_
  exact ratio (scales ι p) hn le_rfl (show c*q ≤ c*a*n by rw [hq,mul_assoc])

def penalty (ι : Type) [DecidableEq ι] [Fintype ι] (a : ℕ) :=
  a + (slots ι+a+1)^slots ι

lemma slots_pos (ι : Type) [Fintype ι] [DecidableEq ι] : 0 < slots ι :=
  Fintype.card_pos_iff.mpr ⟨Sum.inr ⟨(∅ : Finset ι),0⟩⟩

lemma gap (h : z ≤ r) :
    Margin p (r*p^Dim ι) z (small ι p (r-z)) := by
  intro x hx
  refine (add_le_add (mem_small.mp hx) le_rfl).trans_eq ?_
  rw [← Nat.cast_add,← add_mul,Nat.sub_add_cancel h]

lemma bound_aperture (hs : penalty ι a ≤ z) (hq : q = a*n) :
    q ≤ z*(slots ι*n) := by
  rw [hq]
  exact Nat.mul_le_mul ((Nat.le_add_right a _).trans hs) (Nat.le_mul_of_pos_left _ (slots_pos ι))

lemma removable (hs : penalty ι a ≤ z) (hq : q = a*n) (hn : 0 < n) (hz : z ∣ q) :
    ((small ι p (slots ι*n)).card - (small ι p (slots ι*n-q/z)).card)*z ≤
      penalty ι a * (small ι p (slots ι*n)).card := by
  have hx := JetBall.loss (scales ι p) (.inr ⟨(∅ : Finset ι),0⟩) hn le_rfl
    (le_refl (slots ι*n)) hq.le hz (bound_aperture hs hq)
  exact hx.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))

theorem smooth (K : Type) [Field K] [CharP K p]
    (hn : 0 < n) (hq : q = a*n) (hp : c*q^2 < p)
    (h : stepCount ι * (slots ι*n) ≤ c*q) :
    SmoothSections.Smooth q c (penalty ι a) (family p K (included (p:=p) h)) := by
  refine SectionLines.smooth K (included (p:=p) h) (r:=slots ι*n*p^Dim ι)
    (fun x => mem_small.mpr) (fun _ hv => mem_large.mp hv) hp ?_
  intro z hz hC hd
  have hr : q/z ≤ slots ι*n := by
    refine (Nat.div_le_div_right (bound_aperture hC hq)).trans ?_
    rw [Nat.mul_div_cancel_left _ hz]
  exact ⟨small ι p (slots ι*n-q/z),
    (JetBall.increasing (scales ι p) (Nat.sub_le _ _)).trans (included (p:=p) h),
    removable hC hq hn hd, gap hr⟩

end
end ChartIndex
