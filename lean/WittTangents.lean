import JetBounds
import ParameterDifference

/- Invariant tangent operators for the additive Witt group in characteristic p. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
namespace WittTangents
noncomputable section
open Classical Finset MvPolynomial WittTools WittGrading PivotEnergy WittEvaluation SignedWeights JetBounds
open SlotCounts (Slot Expn)
open Finsupp (weight)
open scoped Polynomial

variable {α ι A K : Type} [CommRing A] [Field K] {p s : ℕ} [Fact p.Prime]
variable {f g : Scalar ι s K} {d e : ℤ}

def axis (i : α) : MvPolynomial α A →+* Polynomial A :=
  eval₂Hom Polynomial.C (fun j => if j = i then Polynomial.X else 0)

lemma axis_coeff (i : α) (P : MvPolynomial α A) (m : ℕ) :
    (axis i P).coeff m = P.coeff (Finsupp.single i m) := by
  induction P using MvPolynomial.induction_on generalizing m with
  | C a =>
    by_cases hm : m = 0
    · simp [axis,hm,coeff_C,Polynomial.coeff_C]
    have he : 0 ≠ Finsupp.single i m := by
      intro h
      exact hm (by simpa using DFunLike.congr_fun h.symm i)
    simp [axis,coeff_C,Polynomial.coeff_C,he,hm]
  | add P Q hp hq => simp [map_add,hp,hq]
  | mul_X P j ih =>
    rw [map_mul,show axis i (X j : MvPolynomial α A) =
      if j = i then Polynomial.X else 0 from eval₂Hom_X' _ _ _]
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl,mul_comm]
      cases m with
      | zero => simp [coeff_mul_X']
      | succ m => rw [Polynomial.coeff_X_mul,ih,Finsupp.single_add,coeff_mul_X]
    rw [ite_eq_right h,mul_zero,coeff_mul_X']
    simp [Finsupp.single_eq_of_ne h]

def step (p : ℕ) [Fact p.Prime] (k : Slot ι s) (t : A) : Points ι p s A :=
  fun i => if i = k.1 then digit p (s+1) k.2.val t else 0

lemma step_slot (k : Slot ι s) (t : A) (i : ι) (j : Fin (s+1)) :
    (step p k t i).coeff j = if (i,j) = k then t else 0 := by
  obtain ⟨a,b⟩ := k
  by_cases hi : i = a <;> simp [step,hi,coeff_digit,Fin.ext_iff]

lemma step_change (k : Slot ι s) (t : A) {B : Type} [CommRing B] (φ : A →+* B) (i : ι) :
    change p (s+1) φ (step p k t i) = step p k (φ t) i := by
  simp [step,apply_ite (change p (s+1) φ),change_digit]

lemma digit_one_char [CharP A p] : digit p (s+1) 1 (1:A) = p := by
  have h : WittVector.verschiebung (1:WittVector p A) = p := by
    simpa using WittVector.verschiebung_frobenius (1:WittVector p A)
  simp [digit,h]

lemma step_p [CharP A p] (i : ι) {j k : Fin (s+1)} (he : k.val = j.val + 1) (t : A) (a : ι) :
    p • step p (i,j) t a = step p (i,k) (t^p) a := by
  by_cases ha : a = i
  · simp only [step,ha,ite_true,nsmul_eq_mul,← digit_one_char,digit_product,
      one_pow,one_mul,pow_one,he,add_comm 1]
  simp [step,ha]

def T (p : ℕ) [Fact p.Prime] (k : Slot ι s) (f : Scalar ι s K) :=
  jet p (Finsupp.single k 1) f

def walk (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (k : Slot ι s) (n : ℕ) :
    Scalar ι s K →+* Polynomial (Scalar ι s K) :=
  run (Polynomial.C.comp C) (fun i => change p (s+1) Polynomial.C (vars p (s+1) K i) +
    n • step p k Polynomial.X i)

def move (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (k : Slot ι s) :
    Polynomial (Scalar ι s K) →+* Polynomial (Scalar ι s K) :=
  Polynomial.eval₂RingHom (walk p K k 1) Polynomial.X

lemma move_C (k : Slot ι s) (f : Scalar ι s K) :
    move p K k (Polynomial.C f) = walk p K k 1 f := by
  simp [move]

lemma move_X (k : Slot ι s) : move p K k Polynomial.X = Polynomial.X := by simp [move]

lemma move_series (k : Slot ι s) (f : Scalar ι s K) :
    move p K k (Polynomial.C f) = axis k (series C (vars p (s+1) K) f) := by
  have hc : (axis k).comp C = (Polynomial.C : Scalar ι s K →+* Polynomial (Scalar ι s K)) :=
    RingHom.ext fun a => by simp [axis]
  have hx (i : ι) : change p (s+1) (axis k) (indets p s (Scalar ι s K) i) =
      step p k Polynomial.X i := by
    apply TruncatedWittVector.ext
    intro j
    rw [step_slot]
    change axis k (X (i,j)) = _
    simp [axis]
  rw [move_C,walk,series,run_nat]
  simp only [map_add,change_comp,← RingHom.comp_assoc,hc,hx,one_smul,
    add_comm (step p k Polynomial.X _)]

lemma lift [Infinite K] (k : Slot ι s) : ParameterDifference.Lift (move p K k) (T p k) := by
  refine ⟨move_X k,?_,?_⟩
  · intro a
    rw [move_series,axis_coeff,Finsupp.single_zero]
    exact jet_zero p a
  intro a
  rw [move_series,axis_coeff]
  rfl

lemma iterate_walk (k : Slot ι s) (n : ℕ) (f : Scalar ι s K) :
    (move p K k)^[n] (Polynomial.C f) = walk p K k n f := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply,walk]
    conv_lhs => rw [← run_vars p f,run_nat]
    simp
  | succ n ih =>
    have hc : (move p K k).comp Polynomial.C = walk p K k 1 := RingHom.ext fun a => move_C k a
    have ho : (walk p K k 1).comp C = Polynomial.C.comp (C : K →+* Scalar ι s K) :=
      RingHom.ext fun a => by simp only [RingHom.comp_apply,walk,run_C]
    have ht (i : ι) : change p (s+1) (walk p K k 1) (vars p (s+1) K i) =
        change p (s+1) Polynomial.C (vars p (s+1) K i) + step p k Polynomial.X i := by
      rw [walk,change_run,one_smul]
    rw [Function.iterate_succ_apply',ih,walk,run_nat,walk]
    simp only [map_add,change_comp,← RingHom.comp_assoc,
      hc,ho,ht,map_nsmul,step_change,move_X,
      add_assoc,succ_nsmul']

variable [CharP K p] [Infinite K]

lemma advance (i : ι) {j k : Fin (s+1)} (he : k.val = j.val + 1) :
    (T p (i,j) (K := K))^[p] = T p (i,k) := by
  apply ParameterDifference.Lift.advance (lift _) (lift _)
  intro f
  let L := (Polynomial.expand (Scalar ι s K) p).toRingHom
  have hC : L.comp Polynomial.C = Polynomial.C := RingHom.ext fun a => Polynomial.expand_C _ a
  have hX : L Polynomial.X = Polynomial.X ^ p := Polynomial.expand_X p
  rw [iterate_walk,move_C]
  change _ = L _
  rw [walk,walk,run_nat]
  simp only [map_add,change_comp,← RingHom.comp_assoc,hC,step_p i he,one_smul,step_change,hX]

lemma power_base (i : ι) (j : Fin (s+1)) :
    (T p (i,0) (K := K) (s := s))^[p^j.val] = T p (i,j) := by
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    simp only [Fin.val_castSucc] at ih
    rw [Fin.val_succ,pow_succ,Function.iterate_mul,ih]
    exact advance i rfl
end
end WittTangents
