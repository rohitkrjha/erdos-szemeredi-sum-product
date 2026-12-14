import PairedVariables

/- One distinguished variable, keeping track of both its Taylor
coefficients and the signed weight of each extracted monomial. -/
set_option autoImplicit false
set_option maxHeartbeats 990000
namespace AuxiliaryVariable
noncomputable section
open Classical Finset MvPolynomial SignedWeights PairedVariables
open Finsupp (weight)
open scoped Polynomial

variable {α K : Type} [Field K] {w : α → ℤ} {d a : ℤ}
  {P : MvPolynomial (α ⊕ Unit) K}

def plus (w : α → ℤ) (a : ℤ) : α ⊕ Unit → ℤ := Sum.elim w (fun _ => a)
def axis (α K : Type) [Field K] : MvPolynomial (α ⊕ Unit) K := X (Sum.inr ())
def side (K : Type) [Field K] (i : α) : MvPolynomial (α ⊕ Unit) K := X (Sum.inl i)

def splitVar (α K : Type) [Field K] :
    MvPolynomial (α ⊕ Unit) K →+* MvPolynomial α K[X] :=
  (MvPolynomial.map (uniqueAlgEquiv K Unit).toRingEquiv.toRingHom).comp
    (sumAlgEquiv K α Unit).toRingEquiv.toRingHom

def read (P : MvPolynomial (α ⊕ Unit) K) (x : α →₀ ℕ) : K[X] := (splitVar α K P).coeff x

lemma coeff (P : MvPolynomial (α ⊕ Unit) K) (x : α →₀ ℕ) (n : ℕ) :
    (read P x).coeff n = P.coeff (x.sumElim (Finsupp.single () n)) := by
  change ((MvPolynomial.map (uniqueAlgEquiv K Unit).toRingEquiv.toRingHom
    (sumAlgEquiv K α Unit P)).coeff x).coeff n = _
  rw [coeff_map]
  change ((uniqueAlgEquiv K Unit) _).coeff n = _
  rw [coeff_uniqueAlgEquiv,pair_coeff]

lemma read_bound (hP : Bound (plus w a) d P) (x : α →₀ ℕ) {n : ℕ}
    (hn : (read P x).coeff n ≠ 0) : weight w x + n*a ≤ d := by
  rw [coeff] at hn
  have he := hP _ (mem_support_iff.mpr hn)
  rw [Finsupp.weight_apply,Finsupp.sum_sumElim] at he
  change weight w x + weight (fun _ : Unit => a) (Finsupp.single () n) ≤ d at he
  rwa [Finsupp.weight_single,nsmul_eq_mul] at he

lemma degree {D : ℕ} (hP : Bound (plus (fun _ => 0) 1) D P) (x : α →₀ ℕ) :
    (read P x).natDegree ≤ D := by
  by_cases h : read P x = 0
  · simp [h]
  have he := read_bound hP x (show (read P x).coeff (read P x).natDegree ≠ 0 from Polynomial.leadingCoeff_ne_zero.mpr h)
  simpa [Finsupp.weight_apply] using he

lemma split_const (c : K) : splitVar α K (C c) = C (Polynomial.C c) := by
  simp [splitVar,uniqueAlgEquiv_apply]

lemma split_axis (α K : Type) [Field K] : splitVar α K (axis α K) = C Polynomial.X := by
  simp [axis,splitVar,uniqueAlgEquiv_apply]

lemma split_side (K : Type) [Field K] (i : α) : splitVar α K (side K i) = X i := by
  simp [side,splitVar]

def atConst (α : Type) (t : K) :=
  (MvPolynomial.map (Polynomial.evalRingHom t)).comp (splitVar α K)

lemma at_coeff (P : MvPolynomial (α ⊕ Unit) K) (x : α →₀ ℕ) (t : K) :
    (atConst α t P).coeff x = (read P x).eval t := by
  rw [atConst,RingHom.comp_apply,coeff_map]
  rfl

lemma at_C (α : Type) (t c : K) : atConst α t (C c) = C c := by
  rw [atConst,RingHom.comp_apply,split_const,map_C]
  simp

lemma at_side (t : K) (i : α) : atConst α t (side K i) = X i := by
  rw [atConst,RingHom.comp_apply,split_side,map_X]

lemma at_axis (α : Type) (t : K) : atConst α t (axis α K) = C t := by
  rw [atConst,RingHom.comp_apply,split_axis,map_C]
  simp

lemma highest (hP : Bound (plus w 1) d P) {x : α →₀ ℕ} (hx : d ≤ weight w x)
    (s t : K) : (atConst α s P).coeff x = (atConst α t P).coeff x := by
  rw [at_coeff,at_coeff]
  have hd : (read P x).natDegree = 0 := by
    by_cases h : read P x = 0
    · simp [h]
    have he := read_bound hP x (show (read P x).coeff (read P x).natDegree ≠ 0 from
      Polynomial.leadingCoeff_ne_zero.mpr h)
    rw [mul_one] at he
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd,Polynomial.eval_C,Polynomial.eval_C]

def shift (α : Type) (t : K) :=
  (aeval (R:=K) (Sum.elim (side K : α → _) (fun _ : Unit => C t + axis α K))).toRingHom

lemma shift_C (α : Type) (s t : K) : shift α t (C s) = C s := aeval_C _ _
lemma shift_side (t : K) (i : α) : shift α t (side K i) = side K i :=
  aeval_X (R:=K) (Sum.elim (side K) (fun _ : Unit => C t + axis α K)) (Sum.inl i)
lemma shift_axis (α : Type) (t : K) : shift α t (axis α K) = C t + axis α K :=
  aeval_X (R:=K) (Sum.elim (side K) (fun _ : Unit => C t + axis α K)) (Sum.inr ())

lemma shift_split (α : Type) (t : K) :
    (splitVar α K).comp (shift α t) =
      (MvPolynomial.map (Polynomial.taylorAlgHom t).toRingHom).comp (splitVar α K) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply,RingHom.comp_apply,shift_C,split_const,map_C]
    exact congrArg C (Polynomial.taylor_C _ _).symm
  intro i
  rw [RingHom.comp_apply,RingHom.comp_apply]
  rcases i with j|⟨⟩
  · change splitVar α K (shift α t (side K j)) = MvPolynomial.map _ (splitVar α K (side K j))
    rw [shift_side,split_side,map_X]
  change splitVar α K (shift α t (axis α K)) = MvPolynomial.map _ (splitVar α K (axis α K))
  rw [shift_axis,map_add,split_const,split_axis,map_C,← map_add]
  exact congrArg C ((add_comm ..).trans (Polynomial.taylor_X _).symm)

lemma shift_read (t : K) (P : MvPolynomial (α ⊕ Unit) K) (x : α →₀ ℕ) :
    read (shift α t P) x = Polynomial.taylor t (read P x) := by
  rw [read,← RingHom.comp_apply,shift_split,RingHom.comp_apply,coeff_map]
  rfl

end
end AuxiliaryVariable
