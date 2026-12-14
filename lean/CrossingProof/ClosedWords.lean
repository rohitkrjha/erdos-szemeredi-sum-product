import CrossingProof.Boundary

/- Chapter 8. §8.3. Cyclic boundary words for the contraction argument. A balanced word has the same area after any cyclic shift. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map

variable {V : Type} {G : Map V}

def OpenLift (G : Map V) (l : List (Dart V)) := ∀ u : List Plane, u.length = l.length →
  u.sum = 0 → ∃ f, G.Flow l f ∧ l.map f = u ∧ totalArea f = area u

def Limited (G : Map V) (k : ℕ) :=
  ∃ test : (Dart V → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ u : Dart V → Plane,
    G.Flow [] u → test (fun d => (u d).1) = 0 → totalArea u = 0

abbrev pair {A : Type} (x y : A → ℚ) (d : A) : Plane := (x d,y d)

lemma Flow.pair {l : List (Dart V)} {x y : Dart V → ℚ} (a : G.Flow l x)
    (b : G.Flow l y) : G.Flow l (Map.pair x y) := by
  constructor
  · intro v
    ext <;> simp [Map.pair,Prod.fst_sum,Prod.snd_sum,a.sum,b.sum]
  intro d hd
  exact Prod.ext (a.neg d hd) (b.neg d hd)

lemma list_sum_pair {A : Type} (l : List A) (x y : A → ℚ) :
    (l.map (pair x y)).sum = ((l.map x).sum,(l.map y).sum) := by
  induction l with
  | nil => rfl
  | cons d l ih => rw [List.map_cons,List.sum_cons,ih]; rfl

lemma area_append_closed (l r : List Plane) (h : l.sum+r.sum = 0) :
    area (l++r) = area l + area r := by
  rw [area_append,eq_neg_of_add_eq_zero_left h]
  simp [wedge,mul_comm]

lemma area_cycle (l r : List Plane) (h : l.sum+r.sum = 0) :
    area (l++r) = area (r++l) := by
  rw [area_append_closed l r h,area_append_closed r l ((add_comm ..).trans h),add_comm]

structure Routing (G : Map V) (l : List (Dart V)) where
  route : (Dart V → ℚ) →ₗ[ℚ] (Dart V → ℚ)
  agree : ∀ x d, d ∈ l → route x d = x d
  flow : ∀ x, (l.map x).sum = 0 → G.Flow l (route x)
  areas : ∀ x y, (l.map x).sum = 0 → (l.map y).sum = 0 →
    totalArea (pair (route x) (route y)) = area (l.map (pair x y))

end SumProductProof.Map

end

