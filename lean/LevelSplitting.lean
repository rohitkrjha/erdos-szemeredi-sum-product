import Dilation
import ProbeConversion

/- Separate a single level of the Witt distribution generators.
The remaining exponents form the coefficient monomial. -/
set_option autoImplicit false
set_option maxHeartbeats 970000
namespace LevelSplitting
noncomputable section
open Classical Finset MvPolynomial SignedWeights EncodedTests DistributionDegrees
  GradedRetraction ExponentOperators ExponentDigits PivotEnergy
open SlotCounts (Expn Slot wt)
open Finsupp (weight)

variable {I J K : Type} [Fintype I] [Field K] {p s d D q : ℕ}

def picked (h : Fin (s+1)) (x : Expn I s) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => x (i,h))

def rest (h : Fin (s+1)) (x : Expn I s) : Expn I s :=
  Finsupp.equivFunOnFinite.symm (fun i => if i.2 = h then 0 else x i)

lemma pick_add (h : Fin (s+1)) (x y : Expn I s) :
    picked h (x+y) = picked h x + picked h y := by ext i; rfl

lemma rest_add (h : Fin (s+1)) (x y : Expn I s) :
    rest h (x+y) = rest h x + rest h y := by
  ext i
  by_cases hi : i.2 = h <;> simp [rest,hi]

lemma pick_in (h : Fin (s+1)) (i : I) (n : ℕ) :
    picked h (Finsupp.single (i,h) n) = Finsupp.single i n := by
  ext j
  simp [picked,Finsupp.single_apply]

lemma rest_in (h : Fin (s+1)) (i : I) (n : ℕ) :
    rest h (Finsupp.single (i,h) n) = 0 := by
  ext ⟨j,t⟩
  by_cases ht : t = h
  · simp [rest,ht]
  simp [rest,ht]

lemma pick_out {h k : Fin (s+1)} (hk : k ≠ h) (i : I) (n : ℕ) :
    picked h (Finsupp.single (i,k) n) = 0 := by
  ext j
  simp [picked,hk]

lemma rest_out {h k : Fin (s+1)} (hk : k ≠ h) (i : I) (n : ℕ) :
    rest h (Finsupp.single (i,k) n) = Finsupp.single (i,k) n := by
  ext ⟨j,t⟩
  by_cases ht : t = h <;> simp [rest,ht,Finsupp.single_apply,hk]

lemma pick_zero (h : Fin (s+1)) : picked h (0 : Expn I s) = 0 := by ext i; rfl
lemma rest_zero (h : Fin (s+1)) : rest h (0 : Expn I s) = 0 := by ext i; simp [rest]

lemma by_level (p : ℕ) (h : Fin (s+1)) (x : Expn I s) :
    weight (wt p) x = weight (wt p) (rest h x) + weight (ones I) (picked h x)*p^h.val := by
  induction x using DistributionBasis.on_exponents with
  | zero => simp [pick_zero,rest_zero]
  | next x y ih =>
    obtain ⟨i,t⟩ := y
    rw [map_add,rest_add,pick_add,map_add,map_add,ih,add_mul]
    by_cases he : t = h
    · subst t
      simp [pick_in,rest_in,Finsupp.weight_single,ones,wt,add_assoc]
    rw [pick_out he,rest_out he,map_zero,zero_mul]
    omega

omit [Fintype I] in
lemma resize {f : MvPolynomial I K} (h : Layer (ones I) d f) (m : ℕ) :
    Layer (fun _ => m) (d*m) f := by
  intro x hx
  rw [← h _ hx]
  simp [Finsupp.weight_apply,Finsupp.sum,ones,sum_mul]

variable {A : I → J → K} (h : Fin (s+1)) (Z : J → Scalar I s K) (R : Dilation.Line A d q)

def val (x : Expn I s) : Scalar I s K :=
  mon K (rest h x) * aeval Z (R.L (mon K (picked h x)))

def process : Scalar I s K →ₗ[K] Scalar I s K := op (val h Z R)

lemma apply_mon (x : Expn I s) : process h Z R (mon K x) = val h Z R x := on_mon _ _

lemma unit : process h Z R 1 = 1 := by
  rw [← mon_zero (Slot I s) K,apply_mon,val,pick_zero,rest_zero,mon_zero,mon_zero,
    R.unit,map_one,mul_one]

lemma grade (hp : ∀ j, Layer (wt p) (p^h.val) (Z j)) {n : ℕ} {f : Scalar I s K}
    (hf : Layer (wt p) n f) : Layer (wt p) n (process h Z R f) := by
  refine grading ?_ hf
  intro x
  rw [val,by_level p h x]
  exact mul_at (basis_one K _ _) (subst_at (resize (R.grade (basis_one K _ _)) _) hp)

def misses (h : Fin (s+1)) (f : Scalar I s K) :=
  ∀ x ∈ f.support, ∀ i, x (i,h) = 0

lemma factor_mon (x : Expn I s) (hx : ∀ i, x (i,h) = 0) (f : Scalar I s K) :
    process h Z R (mon K x * f) = mon K x * process h Z R f := by
  have ha : picked h x = 0 := by ext i; exact hx i
  have hb : rest h x = x := by
    ext ⟨i,t⟩
    by_cases he : t = h <;> simp [rest,he,hx]
  apply extend_all
  intro y
  rw [← mon_sum,apply_mon,apply_mon,val,val,rest_add,pick_add,ha,hb,zero_add,mon_sum,mul_assoc]

lemma factor {a : Scalar I s K} (ha : misses h a) (f : Scalar I s K) :
    process h Z R (a * f) = a * process h Z R f := by
  rw [monomials a,sum_mul,map_sum,sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [smul_mul_assoc,map_smul,factor_mon h Z R x (ha x hx),smul_mul_assoc]

lemma deleted (i : I) (f : Scalar I s K) : process h Z R (X (i,h)^q * f) = 0 := by
  rw [monomials f,mul_sum,map_sum]
  apply sum_eq_zero
  intro x _
  have he : X (i,h)^q * mon K x = mon K (x+Finsupp.single (i,h) q) := by
    unfold mon
    rw [monomial_add_single,mul_comm]
  rw [mul_smul_comm,map_smul,he,apply_mon,val,pick_add,pick_in]
  unfold mon
  rw [
    monomial_add_single,mul_comm _ (X i ^ q),R.delete,map_zero,mul_zero,smul_zero]

def line (A : I → J → K) (j : J) (h : Fin (s+1)) : Scalar I s K :=
  ∑ i, A i j • X (i,h)

lemma linear (j : J) (x : Expn I s)
    (hx : 1 + weight (ones I) (picked h x) ≤ d) :
    process h Z R (line A j h * mon K x) = Z j * process h Z R (mon K x) := by
  have hh := R.act j (basis_one K (ones I) (picked h x)) hx
  have he :
      process h Z R (line A j h * mon K x) =
        mon K (rest h x) * aeval Z (R.L (Dilation.form A j * mon K (picked h x))) := by
    rw [line,Dilation.form,sum_mul,map_sum,sum_mul,map_sum,map_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [smul_mul_assoc,map_smul,← mon_step,apply_mon,val,pick_add,pick_in,rest_add,rest_in,
      add_zero,mon_step,smul_mul_assoc,map_smul,map_smul,mul_smul_comm]
  rw [he,hh,map_mul,aeval_X,apply_mon,val,mul_left_comm]

lemma linear_all (p : ℕ) [Fact p.Prime] (j : J) {n : ℕ} {f : Scalar I s K}
    (hf : Layer (wt p) n f) (hd : p^h.val+n ≤ D) (hr : D/p^h.val ≤ d) :
    process h Z R (line A j h * f) = Z j * process h Z R f := by
  apply extend_layer hf
  intro x hx
  apply linear
  refine le_trans ?_ hr
  rw [Nat.le_div_iff_mul_le (pow_pos (Fact.out : Nat.Prime p).pos _),add_mul,one_mul]
  have he := by_level p h x
  omega

end
end LevelSplitting
