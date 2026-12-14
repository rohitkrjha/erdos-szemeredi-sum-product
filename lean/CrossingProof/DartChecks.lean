import CrossingProof.OrbitCount
import CrossingProof.Factoring

/- Chapter 8. §8.3. A scalar function on darts is a circulation when its vertex totals and one symmetric check per edge vanish. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Euler

variable {D J : Type} [Fintype D] {src : D → J} {rev rot : D → D}

def flux (src : D → J) : (D → ℚ) →ₗ[ℚ] (J → ℚ) where
  toFun x i := ∑ d, if src d = i then x d else 0
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by split <;> simp
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => by split <;> simp

def rep (f : D → D) (z : Cycles f) := z.property.choose
omit [Fintype D] in
lemma tag_rep (f : D → D) (z : Cycles f) : tag f (rep f z) = z :=
  Subtype.ext z.property.choose_spec

def symPart (rev : D → D) : (D → ℚ) →ₗ[ℚ] (Cycles rev → ℚ) where
  toFun x z := x (rep rev z) + x (rev (rep rev z))
  map_add' x y := by funext; simp only [Pi.add_apply]; abel
  map_smul' c x := by funext; simp [mul_add]

omit [Fintype D] in
lemma sym_zero (r : Function.Involutive rev) (x : D → ℚ) :
    symPart rev x = 0 ↔ ∀ d, x (rev d) = -x d := by
  have h (d) : (fun d => x d + x (rev d)) (rev d) = x d + x (rev d) := by
    dsimp only
    rw [r d,add_comm]
  obtain ⟨v,hv⟩ := realize (f:=rev) (fun d => x d + x (rev d)) h
  constructor
  · intro eq d
    have e : x (rep rev (tag rev d)) + x (rev (rep rev (tag rev d))) = 0 :=
      congrFun eq (tag rev d)
    rw [← hv,tag_rep,hv,add_comm] at e
    exact eq_neg_of_add_eq_zero_left e
  intro e
  funext z
  change x (rep rev z) + x (rev (rep rev z)) = 0
  rw [e,add_neg_cancel]

def delta (d : D) (a : D) : ℚ := if d = a then 1 else 0

lemma flux_delta (src : D → J) (d : D) :
    flux src (delta d) = delta (src d) := by
  funext i
  change (∑ a, if src a = i then delta d a else 0) = _
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ _)]
  · simp [delta]
  exact fun a _ h => by simp [delta,Ne.symm h]

def dot (z : D → ℚ) : (D → ℚ) →ₗ[ℚ] ℚ where
  toFun y := ∑ d, z d * y d
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum,mul_left_comm c]

lemma dot_delta (z : D → ℚ) (d : D) : dot z (delta d) = z d := by simp [dot,delta]

end SumProductProof.Map.Euler

end

