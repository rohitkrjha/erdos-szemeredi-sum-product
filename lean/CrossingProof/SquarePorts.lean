import CrossingProof.CrossedPair

/- Chapter 8. §8.2. Install the four side labels at their two endpoints. A consistent endpoint assignment is uniquely specified by four indices. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch.Polygon.Spot

open Crossing
variable {N w s k : ℕ} {P : Polygon N w s}
variable (j : P.Spot k) (t : Term k)

abbrev Color := Label t.u × Label t.v
abbrev Tuple := Color t × Color t × Color t × Color t
abbrev Inside := Label t.u × Label t.u × Label t.v × Label t.v

def aux : Space := (Space.atom (Color t) j.q.a).prod ((Space.atom (Color t) j.q.b).prod
  ((Space.atom (Color t) j.q.c).prod (Space.atom (Color t) j.q.d)))

def linked (r : Tuple t) :=
  r.1.1 = r.2.1.1 ∧ r.2.2.1.1 = r.2.2.2.1 ∧
  r.2.1.2 = r.2.2.1.2 ∧ r.1.2 = r.2.2.2.2

def weight (z : P.All.el) (r : Tuple t) :=
  t.t₁ (j.a z) r.1.1 r.1.2 * t.t₂ (j.b z) r.2.1.1 r.2.1.2 *
  t.t₃ (j.c z) r.2.2.1.1 r.2.2.1.2 * t.t₄ (j.d z) r.2.2.2.1 r.2.2.2.2

def place (u : Inside t) : Tuple t :=
  ((u.1,u.2.2.2),(u.1,u.2.2.1),(u.2.1,u.2.2.1),(u.2.1,u.2.2.2))

def recover (v : Tuple t) : Inside t := (v.1.1,v.2.2.1.1,v.2.1.2,v.1.2)

lemma linked_iff (v) : linked t v ↔ v ∈ Set.range (place t) := by
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨recover t v,Prod.ext rfl (Prod.ext (Prod.ext a rfl)
      (Prod.ext (Prod.ext rfl c) (Prod.ext b d)))⟩
  rintro ⟨x,rfl⟩
  exact ⟨rfl,rfl,rfl,rfl⟩

lemma contract (z : P.All.el) : j.resolved t z = ∑ r, if linked t r then j.weight t z r else 0 := by
  have e : Function.LeftInverse (recover t) (place t) := fun _ => rfl
  have f : j.resolved t z = ∑ u, j.weight t z (place t u) := by
    simp only [resolved,Term.contract,Fintype.sum_prod_type,place,weight]
  rw [f]
  apply Fintype.sum_of_injective _ e.injective
  · exact fun v hv => ite_eq_right (mt (linked_iff t v).mp hv)
  exact fun u => (ite_eq_left ((linked_iff t _).mpr ⟨u,rfl⟩)).symm

lemma aux_card : Fintype.card (j.aux t).el ≤ 2^(4*k) := by
  change Fintype.card (Tuple t) ≤ _
  simp only [Tuple,Color,Label,Fintype.card_prod,Fintype.card_fin,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := t.width;omega)

lemma weight_bound {B : ℕ} (h : t.Small B) (z : P.All.el) (r : Tuple t) :
    |j.weight t z r| ≤ 2^(4*(B*k)) := by
  obtain ⟨_,a,b,c,d⟩ := h
  unfold weight
  rw [abs_mul,abs_mul,abs_mul,show 4*(B*k) = B*k+B*k+B*k+B*k by omega,pow_add,pow_add,pow_add]
  gcongr
  · exact a ..
  · exact b ..
  · exact c ..
  exact d ..

end SumProductProof.Patch.Polygon.Spot

end

