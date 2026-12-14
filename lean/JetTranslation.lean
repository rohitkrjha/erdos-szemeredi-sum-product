import JetRecurrence
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/- The same integer matrices act on Taylor coefficients over
every field in which the normalization scalar is nonzero. -/
set_option autoImplicit false
set_option maxHeartbeats 790000
namespace JetTranslation
noncomputable section
open Classical Finset Polynomial JetRecurrence

variable {m b h : ℕ} {K : Type} [Field K]

def poly (u : Index m b) := Classical.choose (uniform u)
def factor (m b : ℕ) := (m.factorial:ℤ)^(m*b)
def matrix (m b : ℕ) (t : ℤ) : Matrix (Index m b) (Index m b) ℤ :=
  Matrix.of fun u v => term (node u.1+t) u.2 (poly v)

lemma modest (u : Index m b) : Modest m (m*b) (poly u) := (Classical.choose_spec (uniform u)).1

lemma origin (v u : Index m b) :
    term (node v.1) v.2 (poly u) = if v = u then factor m b else 0 :=
  (Classical.choose_spec (uniform u)).2 v

lemma factor_ne (m b : ℕ) : factor m b ≠ 0 :=
  pow_ne_zero _ (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero m))

lemma upper (t : ℤ) (v u : Index m b) :
    (matrix m b t v u).natAbs ≤ (2*m.factorial*(t.natAbs + 2*m+1))^(m*b) := by
  refine ((modest u).height _ _).trans (Nat.pow_le_pow_left ?_ _)
  unfold budget
  apply Nat.mul_le_mul_left
  have hn : (node v.1).natAbs < m := by simp [node]
  have := Int.natAbs_add_le (node v.1) t
  omega

lemma small {p : K[X]} (hd : p.natDegree < h) : p ∈ degreeLT K h := by
  rw [mem_degreeLT]
  exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hd)

def packets (K : Type) [Field K] (u : Index m b) : degreeLT K (m*b) :=
  ⟨(poly u).map (Int.castRingHom K),small (lt_of_le_of_lt natDegree_map_le (modest u).deg)⟩

def extract (m b : ℕ) (t : K) : degreeLT K (m*b) →ₗ[K] (Index m b → K) :=
  LinearMap.pi (fun u => (lcoeff K u.2).comp
    ((taylor ((node u.1:K)+t)).comp (degreeLT K (m*b)).subtype))

lemma entry (t : ℤ) (u v : Index m b) :
    extract m b (t:K) (packets K v) u = (matrix m b t u v:K) := by
  change (taylor ((node u.1:K)+(t:K)) ((poly v).map (Int.castRingHom K))).coeff u.2 =
    Int.castRingHom K ((taylor (node u.1+t) (poly v)).coeff u.2)
  rw [← coeff_map, map_taylor, map_add]
  rfl

lemma at_zero (v u : Index m b) :
    extract m b (0:K) (packets K v) u = if u = v then (factor m b:K) else 0 := by
  have h := entry (K:=K) 0 u v
  rw [Int.cast_zero] at h
  rw [h,matrix,Matrix.of_apply,add_zero,origin]
  split <;> simp

lemma combine (x : Index m b → K) :
    extract m b (0:K) (∑ v, x v • packets K v) = (factor m b:K) • x := by
  rw [map_sum]
  funext u
  simp [Finset.sum_apply,at_zero,mul_ite,mul_comm]

lemma bijective (hf : (factor m b:K) ≠ 0) :
    Function.Bijective (extract m b (0:K)) := by
  have hs : Function.Surjective (extract m b (0:K)) := by
    intro x
    exact ⟨_,(combine ((factor m b:K)⁻¹ • x)).trans (smul_inv_smul₀ hf x)⟩
  let := (degreeLTEquiv K (m*b)).symm.finiteDimensional
  have hdim : Module.finrank K (degreeLT K (m*b)) = Module.finrank K (Index m b → K) := by
    rw [(degreeLTEquiv K (m*b)).finrank_eq]
    simp [Index]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs,hs⟩

def reduce (m b : ℕ) (K : Type) [Field K] (t : ℤ) :=
  (matrix m b t).map (Int.castRingHom K)

lemma act (hf : (factor m b:K) ≠ 0) (t : ℤ) (p : degreeLT K (m*b)) :
    (reduce m b K t).mulVec (extract m b 0 p) =
      (factor m b:K) • (extract m b (t:K) p) := by
  have he : ∑ v, extract m b 0 p v • packets K v = (factor m b:K) • p := by
    apply (bijective hf).1
    rw [combine,map_smul]
  rw [← map_smul,← he,map_sum]
  funext u
  rw [Matrix.mulVec,dotProduct,Finset.sum_apply]
  apply sum_congr rfl
  intro v _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,entry,mul_comm]
  rfl

lemma entries (t : ℤ) (v : Index m b) :
    (reduce m b K t).col v = extract m b (t:K) (packets K v) := by
  funext u
  rw [entry]
  rfl

def slide (t : K) (p : degreeLT K h) : degreeLT K h :=
  ⟨taylor t p.val,by rw [mem_degreeLT,degree_taylor]; exact mem_degreeLT.mp p.property⟩

lemma slide_extract (s t : K) (p : degreeLT K (m*b)) :
    extract m b s (slide t p) = extract m b (s+t) p := by
  funext u
  change (taylor ((node u.1:K)+s) (taylor t p.val)).coeff u.2 =
    (taylor ((node u.1:K)+(s+t)) p.val).coeff u.2
  rw [taylor_taylor,add_assoc]

theorem commute (hf : (factor m b:K) ≠ 0) (s t : ℤ) :
    reduce m b K s * reduce m b K t = (factor m b:K) • reduce m b K (s+t) := by
  apply Matrix.ext_of_mulVec_single
  intro v
  rw [← Matrix.mulVec_mulVec,Matrix.mulVec_single_one,entries,Matrix.smul_mulVec,
    Matrix.mulVec_single_one,entries,Int.cast_add]
  have h := act hf s (slide (t:K) (packets K v))
  rwa [slide_extract,zero_add,slide_extract] at h

lemma zero_matrix (K : Type) [Field K] (m b : ℕ) :
    reduce m b K 0 = (factor m b:K) • 1 := by
  ext u v
  change (matrix m b 0 u v:K) = _
  rw [← entry,Int.cast_zero,at_zero,Matrix.smul_apply,Matrix.one_apply]
  split <;> simp

lemma inverse (hf : (factor m b:K) ≠ 0) (t : ℤ) :
    reduce m b K t * reduce m b K (-t) = (factor m b:K)^2 • 1 := by
  rw [commute hf,add_neg_cancel,zero_matrix,smul_smul,sq]

lemma unit_det (hf : (factor m b:K) ≠ 0) (t : ℤ) :
    (reduce m b K t).det ≠ 0 := by
  have ht := congrArg Matrix.det (inverse hf t)
  rw [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,mul_one] at ht
  intro he
  rw [he,zero_mul] at ht
  exact (pow_ne_zero _ (pow_ne_zero _ hf)) ht.symm

theorem det (m b : ℕ) (t : ℤ) : (matrix m b t).det ≠ 0 := by
  intro h
  apply unit_det (K:=ℚ) (Int.cast_ne_zero.mpr (factor_ne m b)) t
  exact (RingHom.map_det (Int.castRingHom ℚ) (matrix m b t)).symm.trans (by simp [h])

theorem inverse_int (m b : ℕ) (t : ℤ) :
    matrix m b t * matrix m b (-t) = factor m b ^ 2 • 1 := by
  have he := inverse (K:=ℚ) (Int.cast_ne_zero.mpr (factor_ne m b)) t
  unfold reduce at he
  rw [← Matrix.map_mul] at he
  ext u v
  have h := congrArg (fun M => M u v) he
  simp only [Matrix.map_apply,Int.coe_castRingHom,Matrix.smul_apply,Matrix.one_apply,
    smul_eq_mul] at h ⊢
  exact_mod_cast h

end
end JetTranslation
