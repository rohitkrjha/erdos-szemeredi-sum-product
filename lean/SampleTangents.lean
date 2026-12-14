import PolynomialSamples

/- Tangent vectors of a large finite sample and the determinant test for isolated points. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace SampleTangents
noncomputable section
open Classical Finset MvPolynomial

variable {ι κ μ : Type} {B D : ℕ}
open PolynomialSamples DegreeCalculus Module

variable {X : Finset (Vec ι)} {x : Vec ι} {p : MvPolynomial ι ℚ}
def grad (p : MvPolynomial ι ℚ) (x : Vec ι) : Vec ι := fun i => eval x (pderiv i p)

def gradients (B : ℕ) (X : Finset (Vec ι)) (x : Vec ι) : Submodule ℚ (Vec ι) where
  carrier := {v | ∃ p : MvPolynomial ι ℚ, p.totalDegree ≤ B ∧ (∀ y ∈ X, eval y p = 0) ∧
    grad p x = v}
  zero_mem' := ⟨0,by simp,by simp,by ext; simp [grad]⟩
  add_mem' := by
    rintro v w ⟨p,hp,hz,rfl⟩ ⟨q,hq,hy,rfl⟩
    exact ⟨p+q,(totalDegree_add ..).trans (max_le hp hq),
      fun y h => by rw [map_add,hz y h,hy y h,add_zero],by ext; simp [grad]⟩
  smul_mem' := by
    rintro a v ⟨p,hp,hz,rfl⟩
    refine ⟨C a*p,(totalDegree_mul ..).trans (by simpa using hp),
      fun y h => by rw [map_mul,hz y h,mul_zero],?_⟩
    ext i
    simp [grad]

variable [Fintype ι] [DecidableEq ι]

lemma det_degree (A : Matrix ι ι (MvPolynomial κ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ B) : A.det.totalDegree ≤ Fintype.card ι * B := by
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_mul ..).trans
  have he (k : ℤ) : (k : MvPolynomial κ ℚ).totalDegree = 0 := by
    rw [← map_intCast (C : ℚ →+* MvPolynomial κ ℚ) k,totalDegree_C]
  rw [he,zero_add]
  apply (totalDegree_finsetProd ..).trans
  exact (sum_le_sum (fun i _ => hA (σ i) i)).trans (by simp)

lemma kernel {A : Matrix ι ι ℚ} {v : Vec ι} (hd : A.det ≠ 0)
    (h : ∀ i, ∑ j, A i j * v j = 0) : v = 0 := by
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_ne_zero.mpr hd))
  rw [Matrix.mulVec_zero]
  exact funext h

lemma small_gradients {u : Vec ι → Vec ι}
    (h : Dense X u (Fintype.card ι*B)) (hc : 2 ≤ X.card) (hx : x ∈ X) :
    gradients B X x < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro ht
  have ha (i : ι) : Pi.single i 1 ∈ gradients B X x := ht.symm ▸ Submodule.mem_top
  have hb (i : ι) : ∃ q : ι → MvPolynomial ι ℚ, (∀ j, (q j).totalDegree ≤ B) ∧
      (∀ j, eval x (q j) = if j = i then 1 else 0) ∧
      (∀ y ∈ X, ∑ j, eval y (q j) * (y j - x j) = 0) := by
    obtain ⟨p,hp,hz,hg⟩ := ha i
    obtain ⟨q,hq,hq0,hq1⟩ := difference x hp
    refine ⟨q,hq,fun j => ?_,fun y hy => ?_⟩
    · rw [hq0]
      exact (congrFun hg j).trans (Pi.single_apply ..)
    rw [← hq1,hz y hy,hz x hx,sub_self]
  choose q hq hq0 hq1 using hb
  let A : Matrix ι ι (MvPolynomial ι ℚ) := Matrix.of q
  have he : (eval x).mapMatrix A = 1 := by
    ext i j
    change eval x (q i j) = _
    rw [hq0,Matrix.one_apply]
    by_cases hi : i = j
    · simp [hi]
    simp [hi,Ne.symm hi]
  have hz : eval x A.det = 0 := by
    apply h.not_isolated (det_degree A hq) hc hx
    intro y hy hn
    rw [RingHom.map_det]
    by_contra hh
    apply hn
    apply sub_eq_zero.mp
    apply kernel hh
    exact fun i => hq1 i y hy
  rw [RingHom.map_det,he,Matrix.det_one] at hz
  exact one_ne_zero hz

omit [DecidableEq ι] in
def Tangent (X : Finset (Vec ι)) (B : ℕ) (x v : Vec ι) :=
  v ≠ 0 ∧ ∀ p : MvPolynomial ι ℚ, p.totalDegree ≤ B →
    (∀ y ∈ X, eval y p = 0) → direction p x v = 0

lemma tangent {u : Vec ι → Vec ι}
    (h : Dense X u (Fintype.card ι*B)) (hc : 2 ≤ X.card) (hx : x ∈ X) :
    ∃ v, Tangent X B x v := by
  obtain ⟨l,hl,hg⟩ := Submodule.exists_le_ker_of_lt_top _ (small_gradients h hc hx)
  let v := fun i => l (Pi.single i 1)
  have he (a : Vec ι) : (∑ i, v i * a i) = l a := by
    have hh : ∑ i, a i • (Pi.single i 1 : Vec ι) = a := by
      ext k
      rw [Finset.sum_apply,sum_eq_single k]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne (Ne.symm hi)]
      · simp
    conv_rhs => rw [← hh,map_sum]
    exact sum_congr rfl fun i _ => by simp [v,mul_comm]
  refine ⟨v,?_,?_⟩
  · intro hz
    exact hl (LinearMap.ext fun a => by rw [← he,hz]; simp)
  intro p hp hz
  exact (he (grad p x)).trans (show l (grad p x) = 0 from hg
    (show grad p x ∈ gradients B X x from ⟨p,hp,hz,rfl⟩))
end
end SampleTangents
