import Mathlib

/- Weighted simplices. The bound for the layer removed at
the boundary follows by packing disjoint translates of it. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
namespace JetBall
noncomputable section
open Classical Finset
open Finsupp (weight)

variable {α : Type} [Fintype α] {u w : α → ℕ} {P r b t z n q : ℕ}

structure Scales (w u : α → ℕ) (P : ℕ) : Prop where
  positive : 0 < P
  exact : ∀ i, w i * u i = P

def cube (u : α → ℕ) (t : ℕ) : Finset (α →₀ ℕ) :=
  (Fintype.piFinset (fun i => range (t*u i))).map Finsupp.equivFunOnFinite.symm.toEmbedding

def ball (w u : α → ℕ) (P r : ℕ) := (cube u (r+1)).filter (fun x => weight w x ≤ r*P)

lemma cube_member {x : α →₀ ℕ} : x ∈ cube u t ↔ ∀ i, x i < t*u i := by
  rw [cube,mem_map_equiv,Fintype.mem_piFinset]
  simp

lemma cube_size (u : α → ℕ) (t : ℕ) : (cube u t).card = t^Fintype.card α * ∏ i, u i := by
  rw [cube,card_map,Fintype.card_piFinset]
  simp only [card_range,prod_mul_distrib,prod_const,card_univ]

omit [Fintype α] in
lemma friendly (h : Scales w u P) (i : α) : 0 < w i ∧ 0 < u i := by
  have hp := h.positive
  rw [← h.exact i] at hp
  exact ⟨Nat.pos_of_mul_pos_right hp,Nat.pos_of_mul_pos_left hp⟩

lemma member (h : Scales w u P) {x : α →₀ ℕ} :
    x ∈ ball w u P r ↔ weight w x ≤ r*P := by
  rw [ball,mem_filter,and_iff_right_of_imp]
  intro hl
  apply cube_member.mpr
  intro i
  apply Nat.lt_of_mul_lt_mul_left (a:=w i)
  calc
    _ ≤ weight w x := by
      rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]
      simpa [smul_eq_mul,mul_comm] using single_le_sum
        (f:=fun j => x j • w j) (fun _ _ => Nat.zero_le _) (mem_univ i)
    _ ≤ r*P := hl
    _ < _ := by rw [mul_left_comm,h.exact,Nat.succ_mul]; exact Nat.lt_add_of_pos_right h.positive

lemma inner (h : Scales w u P) (hl : Fintype.card α * t ≤ r) :
    cube u t ⊆ ball w u P r := by
  intro x hx
  apply (member h).mpr
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]
  calc
    _ ≤ ∑ _ : α, t*P := by
      apply sum_le_sum
      intro i _
      rw [smul_eq_mul]
      exact (Nat.mul_le_mul_right _ (cube_member.mp hx i).le).trans_eq
        (by rw [mul_assoc,mul_comm (u i),h.exact])
    _ ≤ _ := by
      rw [sum_const,card_univ,smul_eq_mul,← mul_assoc]
      exact Nat.mul_le_mul_right _ hl

lemma upper (w u : α → ℕ) (P r : ℕ) :
    (ball w u P r).card ≤ (r+1)^Fintype.card α * ∏ i, u i :=
  (card_filter_le _ _).trans_eq (cube_size ..)

lemma increasing (h : Scales w u P) (h' : b ≤ r) :
    ball w u P b ⊆ ball w u P r := by
  intro x hx
  exact (member h).mpr (((member h).mp hx).trans (Nat.mul_le_mul_right _ h'))

lemma comparison (h : Scales w u P) (hl : Fintype.card α * t ≤ r)
    (hs : q+1 ≤ n*t) :
    (ball w u P q).card ≤ n^Fintype.card α * (ball w u P r).card := by
  refine (upper w u P q).trans ?_
  have hu := card_le_card (inner h hl)
  rw [cube_size] at hu
  refine le_trans ?_ (Nat.mul_le_mul_left _ hu)
  rw [← mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs _)

def layer (w u : α → ℕ) (P r b : ℕ) := ball w u P r \ ball w u P (r-b)

omit [Fintype α] in
lemma shift_weight (h : Scales w u P) (i : α) (j : ℕ) (x : α →₀ ℕ) :
    weight w (x + Finsupp.single i (j*b*u i)) = weight w x + j*(b*P) := by
  rw [map_add,Finsupp.weight_single,smul_eq_mul,mul_assoc,mul_comm (u i),h.exact,mul_assoc]

lemma ordered (h : Scales w u P) (hb : b ≤ r)
    {x y : α →₀ ℕ} (hx : x ∈ layer w u P r b) (hy : y ∈ layer w u P r b)
    {j k : ℕ} (hl : j < k) : weight w x + j*(b*P) < weight w y + k*(b*P) := by
  have hi := (member h).mp (mem_sdiff.mp hx).1
  have lo := lt_of_not_ge (mt (member h).mpr (mem_sdiff.mp hy).2)
  rw [Nat.sub_mul] at lo
  have aux := Nat.mul_le_mul_right (b*P) (Nat.succ_le_of_lt hl)
  rw [Nat.succ_mul] at aux
  have := Nat.mul_le_mul_right P hb
  omega

lemma packing (h : Scales w u P) (hb : b ≤ r) (i : α) (z : ℕ) :
    ((ball w u P r).card - (ball w u P (r-b)).card) * z ≤
      (ball w u P (r+z*b)).card := by
  rw [← card_sdiff_of_subset (increasing h (Nat.sub_le _ _))]
  let f := fun a : (α →₀ ℕ) × ℕ => a.1 + Finsupp.single i (a.2*b*u i)
  have hc : ((layer w u P r b) ×ˢ range z).card = (layer w u P r b).card * z := by
    rw [card_product,card_range]
  change (layer w u P r b).card * z ≤ _
  rw [← hc]
  apply card_le_card_of_injOn f
  · rintro ⟨x,j⟩ hx
    obtain ⟨hx,hj⟩ := mem_product.mp hx
    have hi := (member h).mp (mem_sdiff.mp hx).1
    have ht := (mem_range.mp hj).le
    apply (member h).mpr
    dsimp only [f]
    rw [shift_weight h,add_mul,mul_assoc]
    exact Nat.add_le_add hi (Nat.mul_le_mul_right _ ht)
  rintro ⟨x,j⟩ hx ⟨y,k⟩ hy he
  have ex := (mem_product.mp hx).1
  have ey := (mem_product.mp hy).1
  have hs := congrArg (weight w) he
  simp only [f,shift_weight h] at hs
  have hh : j = k := by
    rcases lt_trichotomy j k with hl|hl|hl
    · exact ((ordered h hb ex ey hl).ne hs).elim
    · exact hl
    · exact ((ordered h hb ey ex hl).ne hs.symm).elim
  subst k
  exact Prod.ext (add_right_cancel he) rfl

lemma positive (h : Scales w u P) (r : ℕ) : 0 < (ball w u P r).card :=
  Finset.card_pos.mpr ⟨0,(member h).mpr (by simp)⟩

lemma bounded (h : Scales w u P) (r : ℕ) :
    (ball w u P r).card ≤ ((r+1)*P)^Fintype.card α := by
  refine (upper w u P r).trans ?_
  rw [mul_pow]
  apply Nat.mul_le_mul_left
  have hh : (∏ _i : α, P) = P^Fintype.card α := by simp
  rw [← hh]
  apply Finset.prod_le_prod
  intro i _
  exact (Nat.le_mul_of_pos_left _ (friendly h i).1).trans_eq (h.exact i)

lemma ratio (h : Scales w u P) {A : ℕ} (hn : 0 < n)
    (hl : Fintype.card α*n ≤ r) (hr : q ≤ A*n) :
    (ball w u P q).card ≤ (A+1)^Fintype.card α * (ball w u P r).card := by
  apply comparison h hl
  rw [Nat.succ_mul]
  omega

lemma loss (h : Scales w u P) (i : α) {A L : ℕ} (hn : 0 < n)
    (hl : Fintype.card α*n ≤ r) (hr : r ≤ L*n) (hq : q ≤ A*n)
    (hz : z ∣ q) (ht : q ≤ z*r) :
    ((ball w u P r).card - (ball w u P (r-q/z)).card) * z ≤
      (L+A+1)^Fintype.card α * (ball w u P r).card := by
  have hh : q/z ≤ r := by
    by_cases he : z = 0
    · simp [he]
    exact (Nat.div_le_div_right ht).trans (by rw [Nat.mul_div_cancel_left _ (by omega)])
  refine (packing h hh i z).trans (ratio h hn hl ?_)
  rw [Nat.mul_div_cancel' hz,add_mul]
  exact Nat.add_le_add hr hq

end
end JetBall
