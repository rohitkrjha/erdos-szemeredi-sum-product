import CrossingProof.Alphabet

/- Chapter 8. §8.2. Count integer subset sums directly in a box. Only a putative subfamily of 2^d+1 rows is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

variable {X T : Type} [Fintype T] {b d : ℕ}

private lemma box_length (hd : 0 < d) :
    2 * ((2^d+1)*2^b)+1 ≤ (2:ℕ)^(b+d+2) := by
  have a : (2:ℕ) ≤ 2^d := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have c : 1 ≤ (2:ℕ)^b := Nat.one_le_two_pow
  rw [pow_add,pow_add]
  nlinarith only [c,Nat.mul_le_mul_right (2^b) a]

lemma max_rows (f : X → T → ℤ) [Fintype X] (h : ∀ x i, |f x i| ≤ 2^b)
    (a : (b+d+2)*Fintype.card T ≤ 2^d)
    (u : Finset (T → ℤ)) (sub : u ⊆ Finset.univ.image f) (hu : AddDissociated (u : Set (T → ℤ))) :
    u.card ≤ 2^d := by
  by_cases ht : Fintype.card T = 0
  · let _ : IsEmpty T := Fintype.card_eq_zero_iff.mp ht
    exact (show u.card ≤ 1 from Finset.card_le_one_iff.mpr (fun _ _ => Subsingleton.elim _ _)).trans
      Nat.one_le_two_pow
  have hd : 0 < d := by
    by_contra! hx
    rw [Nat.eq_zero_of_le_zero hx,pow_zero] at a
    have := Nat.le_mul_of_pos_right (b+0+2) (Nat.pos_of_ne_zero ht)
    omega
  by_contra! k
  obtain ⟨v,hv,cv⟩ := Finset.exists_subset_card_eq (s:=u) (n:=2^d+1) k
  let m := (2^d+1)*2^b
  let S (s : ↥v.powerset) := ∑ y ∈ s.val, y
  have range (s : ↥v.powerset) (i : T) : |S s i| ≤ (m:ℤ) := by
    have z := Finset.mem_powerset.mp s.property
    rw [show S s i = ∑ y ∈ s.val, y i by simp [S,Finset.sum_apply]]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply le_trans (Finset.sum_le_card_nsmul _ _ ((2:ℤ)^b) ?_)
    · rw [nsmul_eq_mul]
      have d' := Finset.card_le_card z
      rw [cv] at d'
      exact_mod_cast Nat.mul_le_mul_right (2^b) d'
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (sub (hv (z hy)))
    exact h x i
  let code (s : ↥v.powerset) (i : T) : Fin (2*m+1) :=
    ⟨(S s i + m).toNat,by have := abs_le.mp (range s i); omega⟩
  have inj : Function.Injective code := by
    intro s t e
    apply Subtype.ext
    apply hu ((Finset.mem_powerset.mp s.property).trans hv)
      ((Finset.mem_powerset.mp t.property).trans hv)
    change S s = S t
    funext i
    have d₁ := (abs_le.mp (range s i)).1
    have d₂ := (abs_le.mp (range t i)).1
    have y : (S s i + m).toNat = (S t i + m).toNat := congrArg Fin.val (congrFun e i)
    omega
  have l := Fintype.card_le_of_injective code inj
  rw [Fintype.card_coe,Finset.card_powerset,Fintype.card_fun,Fintype.card_fin] at l
  have z := l.trans (Nat.pow_le_pow_left (box_length (b:=b) hd) _)
  rw [← pow_mul,pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))] at z
  omega

end SumProductProof.Patch

end

