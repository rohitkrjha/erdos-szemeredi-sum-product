import ExponentOperators

/- Division of exponents by a uniform radix. A linear rule
is applied to the quotients and an algebra map to the residues. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
namespace ExponentDigits
noncomputable section
open Classical Finset MvPolynomial SignedWeights EncodedTests DistributionDegrees
  GradedRetraction ExponentOperators
open Finsupp (weight)

variable {α β K : Type} [Field K] {t D : ℕ} {i : α}

def ones (α : Type) := fun _ : α => (1:ℕ)
def residue (t : ℕ) (x : α →₀ ℕ) := Finsupp.mapRange (fun n => n % t) (by simp) x
def quotient (t : ℕ) (x : α →₀ ℕ) := Finsupp.mapRange (fun n => n / t) (by simp) x

lemma digits (t : ℕ) (x : α →₀ ℕ) :
    residue t x + t • quotient t x = x := by
  ext i
  change x i % t + t • (x i / t) = x i
  exact Nat.mod_add_div _ _

lemma degree (t : ℕ) (x : α →₀ ℕ) :
    weight (ones α) (residue t x) + t * weight (ones α) (quotient t x) =
      weight (ones α) x := by
  simpa only [map_add,map_nsmul,smul_eq_mul] using
    congrArg (weight (ones α)) (digits t x)

lemma split (ht : 0 < t) (x y : α →₀ ℕ) (hx : ∀ i, x i < t) :
    residue t (x+t • y) = x ∧ quotient t (x+t • y) = y := by
  constructor
  · ext i
    change (x i + t * y i) % t = x i
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hx i)]
  ext i
  simp [quotient,Nat.add_mul_div_left _ _ ht,Nat.div_eq_of_lt (hx i)]

lemma shift (ht : 0 < t) (x y : α →₀ ℕ) :
    residue t (x+t • y) = residue t x ∧ quotient t (x+t • y) = quotient t x + y := by
  have h := split ht (residue t x) (quotient t x + y)
    (fun i => Nat.mod_lt (x i) ht)
  rwa [smul_add,← add_assoc,digits] at h

lemma new_place (ht : 0 < t) (x : α →₀ ℕ) (i : α) :
    let e := Finsupp.single i (1:ℕ)
    (residue t (x+e) = residue t x + e ∧ quotient t (x+e) = quotient t x) ∨
    (residue t (x+e) + t • e = residue t x + e ∧ quotient t (x+e) = quotient t x + e) := by
  intro e
  have hlow (j : α) : residue t x j < t := Nat.mod_lt _ ht
  have he : x+e = residue t x + e + t • quotient t x := by
    rw [add_right_comm,digits]
  by_cases hi : residue t x i + 1 < t
  · left
    rw [he]
    apply split ht
    intro j
    by_cases hj : j = i
    · simpa [hj,e] using hi
    simpa [hj,e] using hlow j
  right
  let z := residue t x - Finsupp.single i (residue t x i)
  have hz (j : α) : z j < t := lt_of_le_of_lt (Nat.sub_le _ _) (hlow j)
  have ha : z + t • e = residue t x + e := by
    ext j
    by_cases hj : j = i
    · have h := hlow i
      simp [z,e,hj]
      omega
    simp [z,e,hj]
  have hh : x+e = z+t • (quotient t x+e) := by
    rw [smul_add,add_comm (t • quotient t x),← add_assoc,ha,← he]
  rw [hh,(split ht _ _ hz).1,(split ht _ _ hz).2]
  exact ⟨ha,rfl⟩

variable (u : α → MvPolynomial β K) (F : MvPolynomial α K →ₗ[K] MvPolynomial β K)

def rule (t : ℕ) (x : α →₀ ℕ) :=
  aeval u (mon K (residue t x)) * expand t (F (mon K (quotient t x)))

def join (t : ℕ) : MvPolynomial α K →ₗ[K] MvPolynomial β K :=
  op (rule u F t)

lemma value (t : ℕ) (x : α →₀ ℕ) :
    join u F t (mon K x) = rule u F t x := on_mon _ _

lemma unit (t : ℕ) (hF : F 1 = 1) : join u F t 1 = 1 := by
  rw [← mon_zero α K,value,rule]
  have hr : residue t (0 : α →₀ ℕ) = 0 := by ext i; exact Nat.zero_mod _
  simp [hr,quotient,mon_zero,hF]

lemma grade (t : ℕ) (hu : ∀ i, Layer (ones β) 1 (u i))
    (hF : ∀ {d f}, Layer (ones α) d f → Layer (ones β) d (F f))
    {d f} (h : Layer (ones α) d f) : Layer (ones β) d (join u F t f) := by
  refine grading ?_ h
  intro x
  rw [rule,← degree t x]
  exact mul_at (subst_at (basis_one K (ones α) _) hu)
    (expanded (hF (basis_one K (ones α) _)))

lemma mon_shift (ht : 0 < t) (x y : α →₀ ℕ) :
    join u F t (expand t (mon K y) * mon K x) =
      aeval u (mon K (residue t x)) * expand t (F (mon K y * mon K (quotient t x))) := by
  have h : expand t (mon K y) = mon K (t • y) := expand_monomial _ _ _
  rw [h,← mon_sum,add_comm,value,rule,(shift ht x y).1,(shift ht x y).2,
    add_comm (quotient t x),mon_sum]

lemma mult_shift (ht : 0 < t) (x : α →₀ ℕ) (P : MvPolynomial α K) :
    join u F t (expand t P * mon K x) =
      aeval u (mon K (residue t x)) * expand t (F (P * mon K (quotient t x))) := by
  rw [monomials P,map_sum,sum_mul,map_sum,sum_mul,map_sum,map_sum,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [map_smul,smul_mul_assoc,map_smul,mon_shift u F ht,smul_mul_assoc,
    map_smul,map_smul,mul_smul_comm]

lemma kill (ht : 0 < t) {P : MvPolynomial α K}
    (h : ∀ g, F (P*g) = 0) (g : MvPolynomial α K) :
    join u F t (expand t P * g) = 0 := by
  rw [monomials g,mul_sum,map_sum]
  apply sum_eq_zero
  intro x _
  rw [mul_smul_comm,map_smul,mult_shift u F ht,h,map_zero,mul_zero,smul_zero]

lemma carry (ht : 0 < t) (j : β) (hi : u i = X j)
    (h : ∀ {d g}, Layer (ones α) d g → d+1 ≤ D → F (X i*g) = X j * F g)
    (x : α →₀ ℕ) (hx : (weight (ones α) x + 1) / t ≤ D) :
    join u F t (X i * mon K x) = X j * join u F t (mon K x) := by
  rw [← mon_step,value,value,rule,rule]
  rcases new_place ht x i with ⟨hr,hq⟩|⟨hr,hq⟩
  · rw [hr,hq,mon_step,map_mul,aeval_X,hi,mul_assoc]
  have hh : weight (ones α) (quotient t x) + 1 ≤ D := by
    have ha := degree t (x + Finsupp.single i 1)
    rw [hq,map_add,map_add,Finsupp.weight_single,ones,one_smul] at ha
    apply le_trans _ hx
    rw [Nat.le_div_iff_mul_le ht,mul_comm]
    omega
  have he : mon K (residue t x) * X i =
      mon K (residue t (x + Finsupp.single i 1)) * X i ^ t := by
    rw [mul_comm,← mon_step,← hr,Finsupp.smul_single,smul_eq_mul,mul_one,
      mon,monomial_add_single]
    rfl
  rw [hq,mon_step,h (basis_one K (ones α) _) hh,map_mul,expand_X]
  have ht' := congrArg (aeval (R:=K) u) he
  rw [map_mul,map_mul,map_pow,aeval_X,hi] at ht'
  rw [← mul_assoc,← ht',mul_comm _ (X j),mul_assoc]

end
end ExponentDigits
