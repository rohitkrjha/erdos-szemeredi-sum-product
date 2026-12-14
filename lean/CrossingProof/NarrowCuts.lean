import CrossingProof.ChordTable

/- Chapter 8. §8.2. Freeze the cut messages, pass to a signed spanning set, and combine the intervals in boundary order. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch.Polygon

open Crossing
variable {N w s C : ℕ} {P : Polygon N w s}

lemma Small.interval_span (h : P.Small C) {k a b : ℕ}
    (hk : N*N*k ≤ w) (u : Allowed (P.web.Fat k) a b)
    (slack : 2*C*w+100*w+2 ≤ 2^(35*w)) :
    Spanned P.eval (100*w) (interval s a b) := by
  let S := band a b
  let matchAt (t : P.web.Tag S) z := P.web.Ok z ∧ P.web.tag S z = t
  let entry (t : P.web.Tag S) z := if matchAt t z then P.g z else 0
  let part (t : P.web.Tag S) (x : Bdy w s) := ∑ y : P.Ω.el, entry t (x,y)
  have row (t : P.web.Tag S) : SeparableAt S (X:=terminal w s) (part t) := by
    have e : SeparableAt S (entry t) :=
      (P.sep S).mask (matchAt t) (fun a b => P.web.rect S a b)
    exact e.trace
  have eq (x y : Bdy w s) : splice (interval s a b) x y = (terminal w s).mix S x y := by
    funext i
    change (if i ∈ interval s a b then x i else y i) = if S i.val then x i else y i
    simp [S,band,mem_interval]
  refine spanning part ?_ (fun t x => h.sum_bound (fun y => matchAt t (x,y)) x) ?_ ?_
  · intro x
    unfold eval part
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    by_cases e : P.web.Ok (x,y) <;> simp [entry,matchAt,e]
  · intro t x y
    rw [eq,eq]
    exact row t x y
  apply (Nat.mul_le_mul slack (h.cut hk u)).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma Small.thin (h : P.Small C) {k : ℕ} (hk : N*N*k ≤ w) (hs : 0 < s) (hn : s ≤ N)
    (slack : 2*C*w+100*w+2 ≤ 2^(35*w)) (u : Noncrossing (P.web.Fat k)) :
    Thin P.eval (100*w) (List.ofFn id) := by
  refine triangulate u hs hn ?_ (fun _ _ g => h.interval_span hk g slack)
  rintro _ _ ⟨e,rfl,rfl,_⟩
  exact e.lt

end SumProductProof.Patch.Polygon

end

