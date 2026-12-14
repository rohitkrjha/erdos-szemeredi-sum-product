import NestedBounds
import IntegralExpressions

/- One ordinary variable per Witt input. Their joint weighted filtration
controls rectangular Taylor coefficients by a single cutoff. -/
set_option autoImplicit false
set_option maxHeartbeats 670000
namespace TwoTranslations
noncomputable section
open Classical Finset MvPolynomial SignedWeights NestedBounds
open WittTools WittGrading PivotEnergy WittEvaluation JetBounds IntegralExpressions
open SlotCounts (Slot Expn)
open Finsupp (weight)

variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {p s n : ℕ} [Fact p.Prime]

abbrev Pair (α : Type) (s : ℕ) (K : Type) [Field K] := Nest α (Slot α s) K
def plain (x : α → ℤ) : MvPolynomial α R →+* MvPolynomial α R :=
  eval₂Hom C (fun i => X i + C (x i : R))

lemma plain_C (x : α → ℤ) (a : R) : plain x (C a) = C a := eval₂Hom_C _ _ _
lemma plain_X (x : α → ℤ) (i : α) : plain x (X i : MvPolynomial α R) = X i + C (x i : R) :=
  eval₂Hom_X' _ _ _

lemma plain_map (x : α → ℤ) (φ : R →+* S) (F : MvPolynomial α R) :
    plain x (MvPolynomial.map φ F) = MvPolynomial.map φ (plain x F) := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [map_C,plain_C,plain_C,map_C]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf => simp only [map_mul,map_X,plain_X,hf,map_add,map_intCast]

lemma plain_undo (x : α → ℤ) (F : MvPolynomial α R) :
    plain x (plain (-x) F) = F := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [plain_C,plain_C]
  | add f g hf hg => rw [map_add,map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,hf,plain_X,map_add,plain_X,plain_C,Pi.neg_apply,Int.cast_neg,map_neg,
      add_neg_cancel_right]

lemma plain_degree [Nontrivial R] (x : α → ℤ) (F : MvPolynomial α R) :
    (plain x F).totalDegree ≤ F.totalDegree := by
  conv_lhs => rw [← support_sum_monomial_coeff F,map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  rw [plain,eval₂Hom_monomial,Finsupp.prod]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add]
  apply le_trans _ (le_totalDegree ha)
  refine (totalDegree_finsetProd ..).trans ?_
  apply sum_le_sum
  intro i _
  have h : ((X i : MvPolynomial α R) + C (x i : R)).totalDegree ≤ 1 :=
    (totalDegree_add ..).trans (max_le ((totalDegree_X i).le) (by rw [totalDegree_C]; decide))
  exact (totalDegree_pow ..).trans (by simpa only [mul_one] using Nat.mul_le_mul_left (a i) h)

def move (p s : ℕ) [Fact p.Prime] (x : α → ℤ) : Pair α s K →+* Pair α s K :=
  (MvPolynomial.map (shift (pointZ p s K x))).comp (plain x)

def Near (p : ℕ) [Fact p.Prime] (x : α → ℤ) (n : ℕ) (F : Pair α s K) :=
  Budget (fun _ => -(p:ℤ)^s) (low p) (-(n:ℤ)) (move p s x F)

def Zdeg (p : ℕ) (n : ℕ) (F : Pair α s K) :=
  Budget (fun _ => 0) (deg p) (n:ℤ) F

variable {x : α → ℤ} {F G : Pair α s K} {m : ℕ}

lemma move_C (p : ℕ) [Fact p.Prime] (x : α → ℤ) (a : Scalar α s K) :
    move p s x (C a) = C (shift (pointZ p s K x) a) := by
  rw [move,RingHom.comp_apply,plain_C,map_C]

lemma move_X (p s : ℕ) [Fact p.Prime] (x : α → ℤ) (i : α) :
    move p s x (X i : Pair α s K) = X i + C (x i : Scalar α s K) := by
  rw [move,RingHom.comp_apply,plain_X,map_add,map_X,map_C,map_intCast]

lemma Near.mono (h : Near p x n F) (he : m ≤ n) : Near p x m F :=
  Budget.mono h (by omega)

lemma Near.zero (p n : ℕ) [Fact p.Prime] (x : α → ℤ) : Near p x n (0 : Pair α s K) := by
  rw [Near,map_zero]
  exact Budget.zero _ _ _

lemma Near.all (p : ℕ) [Fact p.Prime] (x : α → ℤ) (F : Pair α s K) : Near p x 0 F := by
  intro i
  rw [const_weight,Nat.cast_zero,neg_zero,neg_mul,sub_neg_eq_add]
  exact (Bound.by_var _ (fun j => by simp [low,place])).mono (by positivity)

lemma Near.add (h : Near p x n F) (k : Near p x n G) : Near p x n (F+G) := by
  rw [Near,map_add]
  exact Budget.add h k

lemma Near.sub (h : Near p x n F) (k : Near p x n G) : Near p x n (F-G) := by
  rw [Near,map_sub]
  exact Budget.sub h k

lemma Near.mul (h : Near p x n F) (k : Near p x m G) : Near p x (n+m) (F*G) := by
  rw [Near,map_mul,Nat.cast_add,neg_add]
  exact Budget.mul h k

lemma Near.scalar {a : Scalar α s K} (h : High (pointZ p s K x) n a) : Near p x n (C a) := by
  rw [Near,move_C]
  exact Budget.coefficient _ h

lemma Near.take (h : Near p x n F) (i : α →₀ ℕ) :
    High (pointZ p s K x) (n - (p:ℤ)^s*i.degree) ((plain x F).coeff i) := by
  have k := h i
  rw [move,RingHom.comp_apply,coeff_map,const_weight,neg_mul] at k
  exact k.mono (by omega)

omit [Fact p.Prime] in
lemma Zdeg.mono (h : Zdeg p n F) (hn : n ≤ m) : Zdeg p m F := Budget.mono h (by omega)
omit [Fact p.Prime] in
lemma Zdeg.add (h : Zdeg p n F) (k : Zdeg p n G) : Zdeg p n (F+G) := Budget.add h k
omit [Fact p.Prime] in
lemma Zdeg.sub (h : Zdeg p n F) (k : Zdeg p n G) : Zdeg p n (F-G) := Budget.sub h k
omit [Fact p.Prime] in
lemma Zdeg.mul (h : Zdeg p n F) (k : Zdeg p m G) : Zdeg p (n+m) (F*G) := by
  rw [Zdeg,Nat.cast_add]
  exact Budget.mul h k
omit [Fact p.Prime] in
lemma Zdeg.pow (h : Zdeg p n F) (r : ℕ) : Zdeg p (r*n) (F^r) := by
  rw [Zdeg,Nat.cast_mul]
  exact Budget.pow h _
omit [Fact p.Prime] in
lemma Zdeg.zero : Zdeg p n (0 : Pair α s K) := Budget.zero _ _ _
omit [Fact p.Prime] in
lemma Zdeg.one : Zdeg p 0 (1 : Pair α s K) := by
  rw [Zdeg,Nat.cast_zero]
  exact Budget.one _ _
omit [Fact p.Prime] in
lemma Zdeg.scalar {a : Scalar α s K} (h : Bound (deg p) n a) : Zdeg p n (C a) :=
  Budget.coefficient _ h
omit [Fact p.Prime] in
lemma Zdeg.coeff (h : Zdeg p n F) (i : α →₀ ℕ) : Bound (deg p) n (F.coeff i) :=
  Budget.coeff h i

def powerVar (p s : ℕ) (i : α) : Scalar α s K := X (i,(0:Fin (s+1))) ^ (p^s)
def gap (p s : ℕ) (i : α) : Pair α s K := C (powerVar p s i) - X i

lemma shift_base (x : α → ℤ) (i : α) :
    shift (pointZ p s K x) (X (i,0)) = X (i,0) + (x i : Scalar α s K) := by
  rw [shift,run_X,← base_apply,map_add,base_apply,base_apply,coeff_vars,change_apply,
    ← base_apply,pointZ,map_intCast,map_intCast]

omit [Fact p.Prime] in
lemma gap_deg (i : α) : Zdeg p (p^s) (gap p s i : Pair α s K) := by
  apply Zdeg.sub
  · apply Zdeg.scalar
    simpa [deg,place,powerVar] using
      (Bound.var (R := K) (deg p) (i,(0:Fin (s+1)))).pow (p^s)
  exact Budget.mono (Budget.variable (fun _ => 0) _ _) (Nat.cast_nonneg _)

omit [Fact p.Prime] in
lemma gap_t (i : α) : (gap p s i : Pair α s K).totalDegree ≤ 1 :=
  (totalDegree_sub ..).trans (by simp)

lemma move_gap (p : ℕ) [Fact p.Prime] [CharP K p] (x : α → ℤ) (i : α) :
    move p s x (gap p s i : Pair α s K) = gap p s i := by
  have he : (x i : Scalar α s K) ^ (p^s) = ↑(x i) := by
    rw [← iterateFrobenius_def,map_intCast]
  rw [gap,map_sub,move_C,move_X,powerVar,map_pow,shift_base,add_pow_char_pow,he,map_add]
  abel

lemma gap_near [CharP K p] (x : α → ℤ) (i : α) :
    Near p x (p^s) (gap p s i : Pair α s K) := by
  rw [Near,move_gap,gap,Nat.cast_pow]
  apply Budget.sub
  · apply Budget.coefficient
    simpa [low,place,powerVar] using
      (Bound.var (R := K) (low p) (i,(0:Fin (s+1)))).pow (p^s)
  exact Budget.variable _ _ _

end
end TwoTranslations
