import CrossingProof.WindowPorts
import CrossingProof.StateFiber

/- Chapter 8. §8.4. Enumerate exterior messages for a fixed wiring. In the contraction of a compatible global state exactly one exterior message vector can contribute. -/
set_option autoImplicit false
set_option maxHeartbeats 1120000
noncomputable section
open Classical
namespace SumProductProof.Window

open Function Map
variable {I K : Type} {b : ℕ} {k : I → ℕ} (w : ∀ i, Window b (k i))

@[ext] structure Boundary (φ : Stubs k → Stubs k) (l : ℕ) where
  msg : Stubs k → Socket ℕ
  fits : Fits φ msg
  small : ∀ s, (msg s).1 < 2^l ∧ (msg s).2 < 2^l

namespace Boundary
variable {φ : Stubs k → Stubs k} {l : ℕ}
def get (y : Boundary φ l) (i : I) (j : Fin (k i)) := y.msg ⟨i,j⟩

def code (φ : Stubs k → Stubs k) (l : ℕ) :
    Boundary φ l ↪ (Stubs k → Socket (Fin (2^l))) where
  toFun y s := (⟨_,(y.small s).1⟩,⟨_,(y.small s).2⟩)
  inj' _ _ e := Boundary.ext (funext fun j => congrArg
    (fun x : Socket (Fin (2^l)) => (x.1.val,x.2.val)) (congrFun e j))
instance [Finite I] : Fintype (Boundary φ l) := by
  let _ := Finite.of_injective _ (code φ l).injective
  exact Fintype.ofFinite _

lemma card [Fintype I] (φ : Stubs k → Stubs k) (l : ℕ) :
    Fintype.card (Boundary φ l) ≤ 2^(2*l*∑ i, k i) := by
  rw [Fintype.card_eq_nat_card]
  refine (Nat.card_le_card_of_injective _ (code φ l).injective).trans ?_
  rw [Nat.card_fun,Nat.card_prod,Nat.card_sigma,pow_mul 2 (2*l),two_mul,pow_add]
  simp
end Boundary

def part {n : ℕ} (A : Window b n) (r : A.V → LocalRule) : (Fin n → Socket ℕ) → ℤ :=
  A.G.partition r A.stub

lemma match_filter [Finite I] {φ : Stubs k → Stubs k} (inv : Involutive φ)
    {l : ℕ} (s : Dart (Vert w) → Socket ℕ) (hs : ∀ d, (s d).1 < 2^l ∧ (s d).2 < 2^l) (r : ℤ) :
    (if (glue w φ inv).Match s then r else 0) = ∑ y : Boundary φ l,
      if ∀ i, (w i).G.Matched (w i).stub (y.get i) (s ∘ inc w i) then r else 0 := by
  let P (y : Boundary φ l) := ∀ i, (w i).G.Matched (w i).stub (y.get i) (s ∘ inc w i)
  have eq (y) (h : P y) : y.msg = s ∘ embedStub w :=
    funext fun u => ((h u.1).leg u.2).symm
  by_cases h : (glue w φ inv).Match s
  · obtain ⟨hi,a⟩ := (match_glue_iff ..).mp h
    let y : Boundary φ l := ⟨_,a,fun _ => hs _⟩
    rw [ite_eq_left h,Fintype.sum_eq_single y]
    · exact (ite_eq_left fun i => ⟨hi i,fun _ => rfl⟩).symm
    exact fun z n => ite_eq_right fun g => n (Boundary.ext (eq z g))
  rw [ite_eq_right h]
  symm
  refine Finset.sum_eq_zero fun y _ => ite_eq_right fun g => h ?_
  rw [match_glue_iff,← eq y g]
  exact ⟨fun i => (g i).flip,y.fits⟩

end SumProductProof.Window

end

