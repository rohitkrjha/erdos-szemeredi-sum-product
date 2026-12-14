import CommonRoutes
import MatrixCoding

/- Final matrices and split rank bounds for families of smooth
sections. All bounds here are integer inequalities. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
namespace MatrixRoutes
noncomputable section
open Classical Finset SubsetShift SubsetBox SectionRoutes UniformLists RouteMoves
  DyadicPlan HubRoutes IntegralArrays CommonRoutes MatrixCoding SmoothSections

variable {ι I J D B V K : Type} [DecidableEq ι] [Fintype ι]
  [DecidableEq D] [Fintype D] [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V]
  [Field K] {P : Budget}
  {r h c C : ℕ} {m : I → ℕ} {y : I → J → ℤ}

def matrix (s : System ι D P r h m y) (i : I) (j : J) :=
  s.right i j * s.left

def amount (ι : Type) [Fintype ι] (c r h k : ℕ) :=
  2 * height ι c (unitSize r h) k + height ι c r h

lemma bounded (s : System ι D P r h m y) (i : I) (j : J) :
    Good (amount ι P.c r h (m i) * P.q) (matrix s i j) := by
  rw [amount,add_mul]
  exact IntegralArrays.join (s.rest i j) s.first

lemma sharpen {q a b d l : ℕ} (hq : 0 < q) (h : a*q ≤ l*(q/d)*b) :
    a*d ≤ l*b := by
  apply Nat.le_of_mul_le_mul_right _ hq
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right d h).trans ?_
  calc
    _ = l*b*(q/d*d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

def minus (F : G ι ℤ → (B → K) →ₗ[K] (V → K)) (r : ℕ) :=
  fun x : Alphabet ι r => LinearMap.toMatrix' (F (point x))

def plus (F : G ι ℤ → (B → K) →ₗ[K] (V → K)) (u : ℕ) (t : ℤ) :=
  fun x : Alphabet ι u => LinearMap.toMatrix' (F (point x * middle t))

omit [Fintype ι] [DecidableEq D] [DecidableEq B] [Fintype V] [DecidableEq V] in
lemma cost_of {x z : D → G ι ℤ} {A : Matrix D D ℤ} {l : ℕ}
    {F : G ι ℤ → (B → K) →ₗ[K] (V → K)} (hF : Smooth P.q P.c P.C F)
    (ha : Serves P x z (l * (P.q/2^r)) A) :
    ArrayActions.cost A (F ∘ x) (F ∘ z) * 2^r ≤ l * Fintype.card (D × B) := by
  have he (w : D → G ι ℤ) : pre F 1 w = F ∘ w := by
    funext i
    simp only [pre,one_mul,Function.comp_apply]
  have hh := ha F hF 1
  rw [he,he] at hh
  rw [Fintype.card_prod]
  exact sharpen P.qpos hh

theorem split_bounds (s : System ι D P r h m y)
    (F : G ι ℤ → (B → K) →ₗ[K] (V → K)) (hF : Smooth P.q P.c P.C F) (j : J) :
    ∃ E E' : I → Matrix (D × V) (D × B) K,
      (∀ i, delta (matrix s i j) (minus F r ∘ s.start)
        (plus F (unitSize r h) (y i j) ∘ s.hub) = E i + E' i) ∧
      (MatrixCoding.stack E).rank * 2^r ≤ lowFee ι P.C * Fintype.card (D × B) ∧
      ∀ i, (E' i).rank * 2^unitSize r h ≤ roundFee ι P.C * Fintype.card (D × B) := by
  obtain ⟨E,E',he,hl,hr⟩ := MatrixCoding.split s.left (fun i => s.right i j)
    (F ∘ (indexed ι r ∘ s.start)) (F ∘ (indexed ι (unitSize r h) ∘ s.hub))
    (fun i => F ∘ (shifted ι (unitSize r h) (y i j) ∘ s.hub))
  exact ⟨E,E',he,(Nat.mul_le_mul_right _ hl).trans (cost_of hF s.common),
    fun i => (Nat.mul_le_mul_right _ (hr i)).trans (cost_of hF (s.later i j))⟩

omit [Fintype D] [DecidableEq D] in
lemma even {f : D → I} (hf : Uniform f) (a b : I) :
    Nat.card {j // f j = a} = Nat.card {j // f j = b} := by
  obtain ⟨T,iT,nT,e,he⟩ := hf
  let w (x : I) : {j // f j = x} ≃ T := {
    toFun j := (e j.val).2
    invFun t := ⟨e.symm (x,t),by rw [← he,e.apply_symm_apply]⟩
    left_inv j := by
      apply Subtype.ext
      change e.symm (x,(e j.val).2) = j.val
      apply e.injective
      rw [e.apply_symm_apply]
      exact Prod.ext (((he j.val).trans j.property).symm) rfl
    right_inv t := by simp }
  exact Nat.card_congr ((w a).trans (w b).symm)

def sizeFactor (ι : Type) [Fintype ι] := 2 * width ι * exponent ι

lemma mask_count (ι : Type) [DecidableEq ι] [Fintype ι] (r : ℕ) :
    Fintype.card (Alphabet ι r) = 2^(sizeFactor ι * r) := by
  rw [size_mask,level,side,jump,unitSize,pow_zero,mul_one,add_zero,← pow_mul,← pow_mul]
  congr 1
  unfold sizeFactor
  ring

end
end MatrixRoutes
