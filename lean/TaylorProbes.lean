import LocalInverse
import BasePowers
import ModularTests

/- Integral Taylor probes. Each block has its own degree bound. -/
set_option autoImplicit false
set_option maxHeartbeats 590000
namespace TaylorProbes
noncomputable section
open Classical Finset MvPolynomial SignedWeights NestedBounds
open PivotEnergy JetBounds IntegralExpressions TwoTranslations BasePowers
open ModularTests (Exp exp_degree)

variable {α K L I R : Type} [Field K] [CommRing R]
variable {s p J E d : ℕ} {x : α → ℤ}

def entry (x : α → ℤ) (H : ZPoly α) (i q : α →₀ ℕ) : ℤ :=
  (plain x (monomial i 1 * H)).coeff q

abbrev Row (α : Type) (D : L → ℕ) := Σ l, Exp α (D l)

def probes (D : L → ℕ) (J : ℕ) (H : L → ZPoly α) (x : α → ℤ) (l : L) :
    Matrix (Row α D) (Exp α J) ℤ :=
  Matrix.of fun i q => if i.1 = l then entry x (H l) i.2.val q.val else 0

def rows (D : L → ℕ) (B : L → Pair α s K) : Row α D → Scalar α s K :=
  fun i => (B i.1).coeff i.2.val

lemma atom_entry (x : α → ℤ) (H : ZPoly α) (i q : α →₀ ℕ) (a : Scalar α s K) :
    a * (entry x H i q : Scalar α s K) = (plain x (monomial i a * ordinary s K H)).coeff q := by
  have he : monomial i a * ordinary s K H = C a * ordinary s K (monomial i 1 * H) := by
    rw [ordinary,map_mul,map_monomial,map_one,← mul_assoc,C_mul_monomial,mul_one]
  rw [he,map_mul,plain_C,coeff_C_mul,ordinary,plain_map,coeff_map]
  rfl

variable [Fintype α]

lemma decode (x : α → ℤ) (H : ZPoly α) (F : Pair α s K) (hd : F.totalDegree ≤ d)
    (q : α →₀ ℕ) :
    ∑ i : Exp α d, F.coeff i.val * (entry x H i.val q : Scalar α s K) =
      (plain x (F * ordinary s K H)).coeff q := by
  have ht : F * ordinary s K H =
      ∑ i : Exp α d, monomial i.val (F.coeff i.val) * ordinary s K H := by
    rw [← sum_mul]
    exact congrArg (· * ordinary s K H) (ModularTests.form_vector hd).symm
  rw [ht,map_sum,coeff_sum]
  exact sum_congr rfl fun i _ => atom_entry x H i.val q _

variable [Fintype L]

lemma decode_block (x : α → ℤ) (D : L → ℕ) (H : L → ZPoly α) (B : L → Pair α s K)
    (l : L) (hd : (B l).totalDegree ≤ D l) (q : Exp α J) :
    ∑ i, rows D B i * (probes D J H x l i q : Scalar α s K) =
      (plain x (B l * ordinary s K (H l))).coeff q.val := by
  rw [← decode _ _ _ hd,Fintype.sum_sigma,sum_eq_single_of_mem l (mem_univ _)]
  · simp [rows,probes]
  intro b _ h
  simp [rows,probes,h]

omit [Fintype α] [Fintype L] in
lemma row_degree (D : L → ℕ) {B : L → Pair α s K} (h : ∀ l, Zdeg p d (B l))
    (i : Row α D) : Bound (deg p) d (rows D B i) := (h _).coeff _

omit [Fintype α] [Fintype L] in
lemma disjoint (D : L → ℕ) (x : α → ℤ) (H : L → ZPoly α)
    {l k : L} (hl : l ≠ k) (i : Row α D) (q r : Exp α J) :
    probes D J H x l i q * probes D J H x k i r = 0 := by
  by_cases h : i.1 = l
  · simp [probes,h,hl]
  simp [probes,h]

def response {β γ : Type} [Fintype β] (w : β → R) (M : Matrix β γ ℤ) (q : γ) : R :=
  ∑ i, w i * (M i q : R)

variable [Fact p.Prime]
def Certified {β γ : Type} [Fintype β] (x : I → α → ℤ) (M : I → L → Matrix β γ ℤ)
    (s N D p : ℕ) [Fact p.Prime] (K : Type) [Field K] :=
  ∀ (t : I) (r : γ), ∃ w : β → Scalar α s K,
    (∀ i, Bound (deg p) D (w i)) ∧
    (∀ i l k q, High (pointZ p s K (x i)) ((N:ℤ)+1)
      (response w (M i l) q - response w (M i k) q)) ∧
    (∀ l q, High (pointZ p s K (x t)) ((N:ℤ)+1)
      (response w (M t l) q - if r = q then 1 else 0))

omit [Fintype α] [Fintype L] in
lemma remove_joint {F : Pair α s K} {x : α → ℤ}
    (h : Near p x (2*J*p^s+1) F) (q : Exp α J) :
    High (pointZ p s K x) (((J*p^s:ℕ):ℤ)+1) ((plain x F).coeff q.val) := by
  apply (h.take q.val).mono
  have he : (q.val.degree:ℤ) ≤ J := by exact_mod_cast q.property
  have ht := mul_le_mul_of_nonneg_left he (show 0 ≤ (p:ℤ)^s by positivity)
  push_cast
  linarith

omit [Fintype α] [Fintype L] in
lemma swap_diag {A F : Scalar α s K} {x : α → ℤ}
    (h : High (pointZ p s K x) (((J*p^s:ℕ):ℤ)+1) (A*F-1))
    (i q : Exp α J) :
    High (pointZ p s K x) (((J*p^s:ℕ):ℤ)+1)
      ((plain x (C A * ordinary s K (plain (-x) (monomial i.val 1)) * C F)).coeff q.val -
        if i = q then 1 else 0) := by
  rw [map_mul,map_mul,plain_C,plain_C,ordinary,plain_map,plain_undo,map_monomial,map_one,
    mul_right_comm,← map_mul,coeff_C_mul,coeff_monomial]
  by_cases he : i = q
  · subst i
    simpa using h
  have hh : i.val ≠ q.val := fun hi => he (Subtype.ext hi)
  simp only [ite_eq_right hh,ite_eq_right he,mul_zero,sub_zero,High,map_zero]
  exact Bound.zero _ _

variable [CharP K p] [Infinite K]

theorem certify {D : L → ℕ} {W : ℕ} {x : I → α → ℤ} {H : L → ZPoly α}
    (h : ∀ t : I, ∃ F : Scalar α s K, ∃ B : L → Pair α s K,
      WittEvaluation.run (RingHom.id K) (pointZ p s K (x t)) F ≠ 0 ∧
      (∀ l, Zdeg p W (B l)) ∧
      (∀ l, J+(B l).totalDegree ≤ D l) ∧
      ∀ i l, Near p (x i) (2*J*p^s+1) (C F - ordinary s K (H l) * B l)) :
    Certified x (fun i => probes D J H (x i)) s (J*p^s) (J*p^s+W) p K := by
  intro t r
  obtain ⟨F,B,hf,hb,hd,hc⟩ := h t
  obtain ⟨A,ha,ha'⟩ := LocalInverse.inverse (J*p^s) hf
  let Q : ZPoly α := plain (-(x t)) (monomial r.val 1)
  let V := C A * ordinary s K Q
  let W' := fun l => V*B l
  have hv : Zdeg p (J*p^s) V := by
    exact ((Zdeg.scalar ha).mul (ordinary_z _)).mono (by omega)
  have ht : V.totalDegree ≤ J := by
    apply (totalDegree_mul ..).trans
    rw [totalDegree_C,zero_add]
    exact (ordinary_t Q).trans ((plain_degree ..).trans
      ((totalDegree_monomial _ one_ne_zero).trans_le (exp_degree r)))
  have hw (l) : (W' l).totalDegree ≤ D l :=
    (totalDegree_mul ..).trans ((Nat.add_le_add_right ht _).trans (hd l))
  let w := rows D W'
  have hh (i : I) (l : L) (q : Exp α J) :
      High (pointZ p s K (x i)) (((J*p^s:ℕ):ℤ)+1)
        ((plain (x i) (V*C F)).coeff q.val - response w (probes D J H (x i) l) q) := by
    have hn := (Near.all p (x i) V).mul (hc i l)
    rw [zero_add,mul_sub,mul_left_comm V, mul_comm (ordinary _ _ _)] at hn
    have hm := remove_joint hn q
    rw [map_sub,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply] at hm
    unfold response w
    rw [decode_block _ _ _ W' _ (hw l)]
    exact hm
  refine ⟨w,row_degree D (fun l => hv.mul (hb l)),?_,?_⟩
  · intro i l k q
    have he := (hh i k q).sub (hh i l q)
    rw [sub_sub_sub_cancel_left] at he
    exact he
  intro l q
  have he := (swap_diag ha' r q).sub (hh t l q)
  change High _ _ ((plain (x t) (V*C F)).coeff q.val - _ - _) at he
  rw [sub_sub_sub_cancel_left] at he
  exact he

omit [Fintype α] [Fintype L] [CharP K p] [Infinite K] in
lemma Certified.mono {β γ : Type} [Fintype β] {x : I → α → ℤ} {M : I → L → Matrix β γ ℤ}
    {N D N' D' : ℕ} (h : Certified x M s N D p K) (hn : N' ≤ N) (hd : D ≤ D') :
    Certified x M s N' D' p K := by
  intro t r
  obtain ⟨w,hw,hc,ht⟩ := h t r
  exact ⟨w,fun i => (hw i).mono (by omega),
    fun i l k q => (hc i l k q).mono (by omega),fun l q => (ht l q).mono (by omega)⟩

end
end TaylorProbes
