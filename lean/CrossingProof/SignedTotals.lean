import CrossingProof.TwosComplement

/- Chapter 8. §8.5. Reindex a sum over the possible witnesses using only injectivity and coverage of the support. Compute products of signs with linear overhead including the value zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}
variable {n : ℕ} {z : I → σ → ℤ}

lemma sum_on_support {M : Type*} [AddCommMonoid M] [Finite α] [Finite β]
    {f : α → M} {g : β → M} (e : α → β) (inj : Function.Injective e)
    (agree : ∀ a, g (e a) = f a) (cover : ∀ b, g b ≠ 0 → b ∈ Set.range e) :
    ∑ᶠ b, g b = ∑ᶠ a, f a := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
  symm
  exact Fintype.sum_of_injective e inj f g
    (fun b h => Classical.byContradiction fun nz => h (cover b nz)) (fun a => (agree a).symm)

lemma Low.prod (t : Finset I) (h : ∀ i ∈ t, Low w S k n (z i)) :
    Low w S (t.card*(k+3*n*n)) n (fun s => ∏ i ∈ t, z i s) := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const 1
  | @insert i t he ih =>
    simp only [Finset.prod_insert he,Finset.card_insert_of_notMem he]
    rw [Nat.succ_mul]
    exact ((h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))).mono (by omega)

lemma Low.sum (t : Finset I) (h : ∀ i ∈ t, Low w S k n (z i)) :
    Low w S (t.card*(k+2*n)) n (fun s => ∑ i ∈ t, z i s) := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const 0
  | @insert i t he ih =>
    simp only [Finset.sum_insert he,Finset.card_insert_of_notMem he]
    rw [Nat.succ_mul]
    exact ((h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))).mono (by omega)

lemma Digits.sum (t : Finset I) (h : ∀ i ∈ t, Digits w S k (z i)) (n : ℕ)
    (b : ∀ s, (∑ i ∈ t, z i s).natAbs ≤ 2^n) :
    Digits w S (t.card*((n+2)*(k+2))) (fun s => ∑ i ∈ t, z i s) :=
  of_low ((Low.sum t (fun i hi => (h i hi).low _)).mono (by exact le_of_eq (by ring))) b

lemma Digits.prod (t : Finset I) (h : ∀ i ∈ t, Digits w S k (z i)) (n : ℕ)
    (b : ∀ s, (∏ i ∈ t, z i s).natAbs ≤ 2^n) :
    Digits w S (t.card*((n+2)*(k+3*(n+2)))) (fun s => ∏ i ∈ t, z i s) :=
  of_low ((Low.prod t (fun i hi => (h i hi).low _)).mono (by exact le_of_eq (by ring))) b

lemma Digits.prod_sign (t : Finset I) (h : ∀ i ∈ t, Digits w S k (z i))
    (b : ∀ i ∈ t, ∀ s, (z i s).natAbs ≤ 1) :
    Digits w S (t.card*(2*(k+6))) (fun s => ∏ i ∈ t, z i s) := by
  refine prod t h 0 ?_
  clear h
  intro s
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t he ih =>
    rw [Finset.prod_insert he,Int.natAbs_mul]
    exact Nat.mul_le_mul (b i (by simp) s) (ih (fun j hj => b j (by simp [hj])))

lemma Digits.eq {x y : σ → ℤ} (a : Digits w S k x) (b : Digits w S l y) (n : ℕ)
    (h : ∀ s, (x s).natAbs ≤ 2^n) (g : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+2)*(k+l+2)) (fun s => x s = y s) := by
  have r : (Codec.signed n).Easy w S k (fun s => ⟨x s,h s⟩) := Codec.easy_signed_iff.mpr a
  have t : (Codec.signed n).Easy w S l (fun s => ⟨y s,g s⟩) := Codec.easy_signed_iff.mpr b
  simpa only [Codec.len_signed,Subtype.mk.injEq] using r.eq t

end SumProductProof

end

