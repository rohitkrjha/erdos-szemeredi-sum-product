import CrossingProof.Columns

/- Chapter 8. §8.7. One external posting at the all-zero address gives a fixed right-hand side to an inequality. All other addresses contribute zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
namespace SumProductProof.Second.Columns

open Multiset
variable {s : Scale} {R C E : Type}

def bound (s : Scale) (f : R → C → ℤ) (limit : C → ℤ) : Columns s R C where
  row := f
  ext u c := if u.1 = s.zeroID then -limit c else 0
  threshold _ := false

lemma bound_iff (f : R → C → ℤ) (limit : C → ℤ) (m : Multiset R) (x : s.Input) :
    (bound s f limit).holds m x ↔ ∀ c, (m.map f).sum c ≤ limit c := by
  simp [holds,bound,← sub_eq_add_neg]

def cap (s : Scale) (f : R → ℤ) (k : ℤ) : Columns s R Unit :=
  bound s (fun a _ => f a) (fun _ => k)

lemma cap_iff (f : R → ℤ) (k : ℤ) (m : Multiset R) (x : s.Input) :
    (cap s f k).holds m x ↔ (m.map f).sum ≤ k := by
  rw [cap,bound_iff]
  have h (c : Unit) : (m.map (fun a (_ : Unit) => f a)).sum c = (m.map f).sum := by
    rw [Pi.multiset_sum_apply,map_map]
    rfl
  simp only [h,forall_const]

end SumProductProof.Second.Columns

end

