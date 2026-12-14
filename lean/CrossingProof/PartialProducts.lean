import CrossingProof.FullAdder

/- Chapter 8. §8.3. Schoolbook multiplication, with the input registers shared by the shifted product and the masked row. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}
variable {x y : σ → ℤ} {n : ℕ}

namespace Low
lemma mask {a : σ → Bool} (h : Low w S k n x) (b : Bit w S l a) :
    Low w S (k+l+n) n (fun s => if a s then x s else 0) := by
  let T := lowBits n x ∪ {a}
  have p : Low w T 0 n x := input Set.subset_union_left
  have q : Bit w T 0 a := .input (.inr rfl)
  apply after _ (Makes.union h b)
  refine (assemble (k:=1) (fun i hi => ?_)).mono (by simp)
  exact (q.map₂ (p.bit hi) (fun t v => if t then v else (0 : ℤ).testBit i)).congr
    (by intro s; cases a s <;> simp)

private lemma shift_add (u v : ℤ) :
    Int.bit false (u * v.div2) + (if v.bodd then u else 0) = u*v := by
  have eq := Int.bodd_add_div2 v
  cases e : v.bodd <;> simp [e, Int.bit_val] at eq ⊢ <;> linear_combination u * eq

lemma mul (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+3*n*n) n (fun s => x s * y s) := by
  induction n generalizing S k l y with
  | zero => exact empty
  | succ n ih =>
    let T := lowBits (n+1) x ∪ lowBits (n+1) y
    have p : Low w T 0 (n+1) x := input Set.subset_union_left
    have q : Low w T 0 (n+1) y := input Set.subset_union_right
    have shifted := prepend (.const (k:=0) false) (ih (p.cut (Nat.le_succ n)) q.div2)
    have addRow := shifted.add (p.mask q.bodd)
    apply after _ (Makes.union h g)
    exact (addRow.congr (fun _ => shift_add ..)).mono (by nlinarith)

end Low

end SumProductProof

end

