import ChartTests
import Mathlib.LinearAlgebra.Matrix.Kronecker

/- A matrix decoder built from polarized local Taylor probes. -/
set_option autoImplicit false
set_option maxHeartbeats 1320000
namespace DecodingMatrices
noncomputable section
open Classical Finset SubsetShift WittChart ChartIndex ChartSections MvPolynomial
  SignedWeights BlockPolynomials BlockTests ChartChannels ChartTests IntegralExpressions
  JetBounds TaylorProbes
open scoped Kronecker

variable {ι J K I L U W : Type} [DecidableEq ι] [Fintype ι] [Fintype J] [Field K]
  [Fintype U] [DecidableEq W] {p : ℕ} [Fact p.Prime] [CharP K p] {r d l N : ℕ}

def CertifiedAt (ι : Type) [Fintype ι] (p l N : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (x : I → J → ℤ) (S : I → L → Matrix U W ℤ) :=
  ∀ t : I, ∀ a : W, ∃ w : U → Scalars J ι K,
    (∀ u, Per p l (w u)) ∧
    (∀ i k k' q, High (pointZ p (Dim ι) K (x i)) ((N:ℤ)+1)
      (response w (S i k) q - response w (S i k') q)) ∧
    (∀ k q, High (pointZ p (Dim ι) K (x t)) ((N:ℤ)+1)
      (response w (S t k) q - if a = q then 1 else 0))

def together {B V : Type} (P : J → Matrix V B K) : Matrix (J → V) (J → B) K :=
  Matrix.of fun x y => ∏ j, P j (x j) (y j)

def castMat (K : Type) [Field K] (S : Matrix U W ℤ) : Matrix U W K :=
  S.map Int.cast

def decode (h : small ι p r ⊆ large ι p d) (g : J → G ι ℤ)
    (w : W → U → Scalars J ι K) :
    Matrix ((J → Tiny ι p r) × W) ((J → Big ι p d) × U) K :=
  Matrix.of fun b v => (atomAt K (liftIndex h b.1) *
    transfer p K g (w b.2 v.2)).coeff (index v.1)

def columns (P : J → Matrix (Big ι p d) (Tiny ι p r) K) (c : J → Tiny ι p r) :=
  fun j v => P j v (c j)

omit [CharP K p] [DecidableEq ι] [Fintype J] [Fact p.Prime] [DecidableEq W] in
lemma response_bound {w : U → Scalars J ι K} (hw : ∀ u, Per p l (w u))
    (S : Matrix U W ℤ) (q : W) : Per p l (response w S q) := by
  intro j
  apply Bound.sum
  intro u _
  have h : Bound (localWeight j (cost ι p)) 0 (S u q : Scalars J ι K) := by
    rw [← map_intCast (C : K →+* Scalars J ι K)]
    exact Bound.const _ _
  exact ((hw u j).mul h).mono (by omega)

omit [CharP K p] [DecidableEq W] in
lemma multiplication (h : small ι p r ⊆ large ι p d) (g : J → G ι ℤ)
    (w : W → U → Scalars J ι K) (S : Matrix U W ℤ)
    (P : J → Matrix (Big ι p d) (Tiny ι p r) K)
    (b c : J → Tiny ι p r) (a q : W) :
    (decode h g w * (together P ⊗ₖ castMat K S)) (b,a) (c,q) =
      reading h b g (columns P c) (response (w a) S q) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_comm,response,map_sum]
  apply sum_congr rfl
  intro u _
  have hl : w a u * (S u q : Scalars J ι K) = (S u q : K) • w a u := by
    rw [smul_eq_C_mul,map_intCast,mul_comm]
  rw [hl,map_smul,smul_eq_mul]
  let f := atomAt K (liftIndex h b) * transfer p K g (w a u)
  change ∑ v : J → Big ι p d, f.coeff (index v) *
      ((∏ j, P j (v j) (c j)) * (S u q : K)) =
    (S u q : K) * ∑ v : J → Big ι p d, f.coeff (index v) * ∏ j, P j (v j) (c j)
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype J] in
lemma good_columns (h : small ι p r ⊆ large ι p d) (g : J → G ι ℤ)
    (P : J → Matrix (Big ι p d) (Tiny ι p r) K) (bad : Finset J)
    (hg : ∀ j ∉ bad, P j = LinearMap.toMatrix' (family p K h (g j)))
    (c : J → Tiny ι p r) :
    ∀ j ∉ bad, columns P c j ∈ LinearMap.range (family p K h (g j)) := by
  intro j hj
  refine ⟨Pi.single (c j) 1,?_⟩
  funext v
  rw [columns,hg j hj,LinearMap.toMatrix'_apply]

omit [CharP K p] [Fact p.Prime] in
lemma projected (h : small ι p r ⊆ large ι p d)
    (P : J → Matrix (Big ι p d) (Tiny ι p r) K) (b c : J → Tiny ι p r) :
    (∏ j, projectTo K h (columns P c j) (b j)) =
      together (fun j => LinearMap.toMatrix' (projectTo K h) * P j) b c := by
  refine prod_congr rfl ?_
  intro j _
  rw [← LinearMap.toMatrix'_mulVec]
  rfl

omit [CharP K p] in
lemma delta (h : small ι p r ⊆ large ι p d) (g : J → G ι ℤ)
    (P : J → Matrix (Big ι p d) (Tiny ι p r) K)
    (b c : J → Tiny ι p r) (a q : W) :
    reading h b g (columns P c) (if a = q then 1 else 0) =
      (together (fun j => LinearMap.toMatrix' (projectTo K h) * P j)
        ⊗ₖ (1 : Matrix W W K)) (b,a) (c,q) := by
  rw [Matrix.kronecker_apply,Matrix.one_apply]
  split
  · rw [reading_one,projected,mul_one]
  rw [map_zero,mul_zero]

omit [DecidableEq W] in
lemma decode_at (h : small ι p r ⊆ large ι p d) (g : J → G ι ℤ)
    (w : W → U → Scalars J ι K) (hw : ∀ a u, Per p l (w a u))
    (hd : stepCount ι*(r+l) ≤ d) (S T : Matrix U W ℤ)
    (t : J → ℤ) (P : J → Matrix (Big ι p d) (Tiny ι p r) K) (bad : Finset J)
    (hn : (Fintype.card J*r + bad.card*d)*p^Dim ι ≤ N)
    (hg : ∀ j ∉ bad, P j = LinearMap.toMatrix' (family p K h (target g t j)))
    (hz : ∀ a q, High (pointZ p (Dim ι) K t) ((N:ℤ)+1)
      (response (w a) S q - response (w a) T q)) :
    decode h g w * (together P ⊗ₖ (castMat K S - castMat K T)) = 0 := by
  have he : together P ⊗ₖ (castMat K S - castMat K T) =
      together P ⊗ₖ castMat K S - together P ⊗ₖ castMat K T := by
    ext ⟨x,u⟩ ⟨b,q⟩
    simp only [Matrix.kronecker_apply,Matrix.sub_apply,mul_sub]
  rw [he,Matrix.mul_sub]
  ext ⟨b,a⟩ ⟨c,q⟩
  rw [Matrix.sub_apply,multiplication,multiplication,← map_sub,Matrix.zero_apply]
  exact reading_zero h b g t _ bad (good_columns h _ P bad hg c) hd hn
    ((response_bound (hw a) S q).sub (response_bound (hw a) T q)) (hz a q)

lemma decode_here (h : small ι p r ⊆ large ι p d) (g : J → G ι ℤ)
    (w : W → U → Scalars J ι K) (hw : ∀ a u, Per p l (w a u))
    (hd : stepCount ι*(r+l) ≤ d) (S : Matrix U W ℤ)
    (t : J → ℤ) (P : J → Matrix (Big ι p d) (Tiny ι p r) K) (bad : Finset J)
    (hn : (Fintype.card J*r + bad.card*d)*p^Dim ι ≤ N)
    (hg : ∀ j ∉ bad, P j = LinearMap.toMatrix' (family p K h (target g t j)))
    (hz : ∀ a q, High (pointZ p (Dim ι) K t) ((N:ℤ)+1)
      (response (w a) S q - if a = q then 1 else 0)) :
    decode h g w * (together P ⊗ₖ castMat K S) =
      together (fun j => LinearMap.toMatrix' (projectTo K h) * P j)
        ⊗ₖ (1 : Matrix W W K) := by
  ext ⟨b,a⟩ ⟨c,q⟩
  rw [multiplication,← delta h g,← sub_eq_zero,← map_sub]
  have hh : Per p l (if a = q then (1 : Scalars J ι K) else 0) := by
    split
    · exact per_one
    exact fun j => Bound.zero _ _
  exact reading_zero h b g t _ bad (good_columns h _ P bad hg c) hd hn
    ((response_bound (hw a) S q).sub hh) (hz a q)

def Robust {B V M : Type} [Fintype V] (β : ℝ) (S : I → L → Matrix U W K) (first : L)
    (π : Matrix B V K) (F : I → J → M → Matrix V B K) :=
  ∀ (t : I) (mask : J → M), ∃ D : Matrix ((J → B) × W) ((J → V) × U) K,
    ∀ (i : I) (P : J → Matrix V B K) (bad : Finset J),
      (bad.card : ℝ) ≤ β * Fintype.card J →
      (∀ j ∉ bad, P j = F i j (mask j)) →
      (∀ k, D * (together P ⊗ₖ (S i first - S i k)) = 0) ∧
      (i = t → D * (together P ⊗ₖ S i first) =
        together (fun j => π * P j) ⊗ₖ (1 : Matrix W W K))

theorem decoder {M : Type} {x : I → J → ℤ} {S : I → L → Matrix U W ℤ}
    (h : small ι p r ⊆ large ι p d) (ht : CertifiedAt ι p l N K x S) (first : L)
    (β : ℝ) (φ : M → G ι ℤ) (hd : stepCount ι*(r+l) ≤ d)
    (hn : ∀ b : ℕ, (b : ℝ) ≤ β * Fintype.card J →
      (Fintype.card J*r + b*d)*p^Dim ι ≤ N) :
    Robust β (fun i k => castMat K (S i k)) first (LinearMap.toMatrix' (projectTo K h))
      (fun i j m => LinearMap.toMatrix' (family p K h (φ m * middle (x i j)))) := by
  intro t mask
  choose w hw he hr using ht t
  let g := φ ∘ mask
  refine ⟨decode h g w,?_⟩
  intro i P bad hb hg
  refine ⟨fun k => decode_at h g w hw hd _ _ (x i) P bad (hn _ hb) hg
    (fun a q => he a i first k q),?_⟩
  rintro rfl
  exact decode_here h g w hw hd _ (x i) P bad (hn _ hb) hg (fun a q => hr a first q)

end
end DecodingMatrices
