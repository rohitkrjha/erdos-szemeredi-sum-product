import ScaledRows

/- A finite integer polynomial test remains a test over every field
of sufficiently large characteristic. -/
set_option autoImplicit false
set_option maxHeartbeats 510000
namespace ModularTests
noncomputable section
open Classical Finset MvPolynomial ScaledRows

variable {ι J K R : Type} [Field K] [CommRing R] {B p : ℕ}

def Exp (ι : Type) (B : ℕ) := {x : ι →₀ ℕ // x.degree ≤ B}
instance [Finite ι] : Fintype (Exp ι B) := (Finsupp.finite_of_degree_le B).fintype

variable [Finite ι]

def form (w : Exp ι B → R) : MvPolynomial ι R := ∑ e, monomial e.val (w e)
def vector (B : ℕ) (f : MvPolynomial ι R) : Exp ι B → R := fun e => f.coeff e.val

lemma vector_form (w : Exp ι B → R) : vector B (form w) = w := by
  funext e
  rw [vector,form,coeff_sum,sum_eq_single e,coeff_monomial,ite_eq_left rfl]
  · intro a _ h
    rw [coeff_monomial,ite_eq_right (fun he => h (Subtype.ext he))]
  simp

omit [Finite ι] in
lemma exp_degree (e : Exp ι B) : (e.val.sum (fun _ n => n)) ≤ B := by
  have h := e.property
  rwa [Finsupp.degree_apply] at h

lemma form_degree (w : Exp ι B → R) : (form w).totalDegree ≤ B := by
  refine totalDegree_finsetSum_le ?_
  intro e _
  by_cases hz : w e = 0
  · simp [hz]
  rw [totalDegree_monomial _ hz]
  exact exp_degree e

lemma form_vector {f : MvPolynomial ι R} (hd : f.totalDegree ≤ B) :
    form (vector B f) = f := by
  apply MvPolynomial.ext
  intro e
  by_cases h : e.degree ≤ B
  · exact congrFun (vector_form (vector B f)) (⟨e,h⟩ : Exp ι B)
  have hn : e ∉ f.support := by
    intro he
    apply h
    rw [Finsupp.degree_apply]
    exact (le_totalDegree he).trans hd
  rw [notMem_support_iff.mp hn,form,coeff_sum]
  exact sum_eq_zero fun i _ => by
    rw [coeff_monomial,ite_eq_right (fun he : i.val = e => h (he ▸ i.property))]

def sample (B : ℕ) (x : J → ι → ℤ) : Matrix J (Exp ι B) ℤ :=
  Matrix.of fun i e => e.val.prod (fun j d => (x i j)^d)

lemma sample_form (x : J → ι → ℤ) (w : Exp ι B → R) (i : J) :
    ((sample B x).map (Int.castRingHom R)).mulVec w i =
      eval (fun j => ↑(x i j)) (form w) := by
  simp only [Matrix.mulVec,dotProduct,form,map_sum,eval_monomial,sample,
    Matrix.map_apply,Matrix.of_apply,Finsupp.prod,map_prod,map_pow]
  exact sum_congr rfl fun _ _ => mul_comm _ _

section
variable {I : Type} [Fintype I] [Fintype J]
def gram (M : Matrix J I ℤ) := M.transpose * M

lemma cast_gram (M : Matrix J I ℤ) :
    (Int.castRingHom R).mapMatrix (gram M) =
      (M.map (Int.castRingHom R)).transpose * (M.map (Int.castRingHom R)) := by
  ext i j
  simp [gram,Matrix.mul_apply]

lemma gram_ne_zero (M : Matrix J I ℤ)
    (h : ∀ v, (M.map (Int.castRingHom ℚ)).mulVec v = 0 → v = 0) : (gram M).det ≠ 0 := by
  let Q := M.map (Int.castRingHom ℚ)
  have he : LinearMap.ker Q.mulVecLin = ⊥ := LinearMap.ker_eq_bot'.mpr h
  have hi : Function.Injective (Q.transpose * Q).mulVec :=
    LinearMap.ker_eq_bot.mp ((Matrix.ker_mulVecLin_transpose_mul_self Q).trans he)
  have hn := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hi)
  intro h0
  have hc := (Int.castRingHom ℚ).map_det (gram M)
  rw [h0,map_zero,cast_gram] at hc
  exact hn.ne_zero hc.symm

lemma preserve [CharP K p] (M : Matrix J I ℤ)
    (h : ∀ v, (M.map (Int.castRingHom ℚ)).mulVec v = 0 → v = 0)
    (hp : (gram M).det.natAbs < p) (v : I → K)
    (hv : (M.map (Int.castRingHom K)).mulVec v = 0) : v = 0 := by
  have hn : ((Int.castRingHom K).mapMatrix (gram M)).det ≠ 0 := by
    rw [← RingHom.map_det,Int.coe_castRingHom,ne_eq,CharP.intCast_eq_zero_iff K p,
      ← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact fun hd => hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (gram_ne_zero M h)) hd)
  apply Matrix.eq_zero_of_mulVec_eq_zero hn
  rw [cast_gram,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero]
end

theorem transfer [Fintype J] (x : J → ι → ℤ)
    (h : Tests (fun y => y ∈ Set.range x) B) :
    ∃ d : ℕ, ∀ (p : ℕ), d < p → ∀ (K : Type) [Field K] [CharP K p]
      (f : MvPolynomial ι K), f.totalDegree ≤ B →
      (∀ i, eval (fun j => ↑(x i j)) f = 0) → f = 0 := by
  let M := sample B x
  have he (v : Exp ι B → ℚ) (hv : (M.map (Int.castRingHom ℚ)).mulVec v = 0) :
      v = 0 := by
    have ht : form v = 0 := by
      apply h _ (form_degree v)
      rintro _ ⟨i,rfl⟩
      rw [← sample_form]
      exact congrFun hv i
    rw [← vector_form v,ht]
    ext
    simp [vector]
  refine ⟨(gram M).det.natAbs,?_⟩
  intro p hp K _ _ f hf hz
  have hh : vector B f = 0 := by
    apply preserve M he hp
    funext i
    rw [show M = sample B x from rfl,sample_form,form_vector hf]
    exact hz i
  rw [← form_vector hf,hh]
  simp [form]

omit [Finite ι] in
lemma each_le (e : Exp ι B) (i : ι) : e.val i ≤ B := by
  by_cases h : e.val i = 0
  · simp [h]
  exact le_trans (single_le_sum (f := fun j => e.val j) (fun _ _ => Nat.zero_le _)
    (Finsupp.mem_support_iff.mpr h)) (exp_degree e)

section
variable [Fintype J]
lemma card_le : Fintype.card (Exp J B) ≤ (B+1)^Fintype.card J := by
  let L : Exp J B → J → Fin (B+1) := fun e i => ⟨e.val i,Nat.lt_succ_of_le (each_le _ _)⟩
  have hL : Function.Injective L := fun _ _ h =>
    Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective L hL

lemma card_ge {r : ℕ} (hr : Fintype.card J*r ≤ B) :
    (r+1)^Fintype.card J ≤ Fintype.card (Exp J B) := by
  let f (u : J → Fin (r+1)) := Finsupp.equivFunOnFinite.symm fun i => (u i).val
  have h (u : J → Fin (r+1)) : (f u).degree ≤ B := by
    rw [Finsupp.degree_apply]
    apply le_trans _ hr
    calc
      _ ≤ ∑ i ∈ (f u).support, r :=
        sum_le_sum fun i _ => Nat.le_of_lt_succ (u i).isLt
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_le_univ _)
  let L : (J → Fin (r+1)) → Exp J B := fun u => ⟨f u,h u⟩
  have hL : Function.Injective L := by
    intro a b he
    have ht : f a = f b := congrArg Subtype.val he
    exact funext fun i => Fin.ext (DFunLike.congr_fun ht i)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective L hL
end
end
end ModularTests
