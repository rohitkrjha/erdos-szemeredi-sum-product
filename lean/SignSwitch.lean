import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- A sign design is invariant under toggling each individual
coordinate. The row index may have repetitions. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
namespace SignSwitch
noncomputable section
open Classical Finset

variable {I J U : Type} {A : I → J → ℤ}

structure Design (A : I → J → ℤ) : Prop where
  signs : ∀ i j, A i j = 1 ∨ A i j = -1
  toggle : ∀ j, ∃ π : Equiv.Perm I, (∀ i, A (π i) j = -A i j) ∧
    ∀ i k, k ≠ j → A (π i) k = A i k

def board (J U : Type) (i : (J → Bool) × U) (j : J) : ℤ :=
  if i.1 j then 1 else -1

def flip (j : J) (i : (J → Bool) × U) :=
  ((fun k => if k = j then !(i.1 k) else i.1 k),i.2)

lemma symmetry (J U : Type) : Design (board J U) := by
  refine ⟨fun i j => by unfold board; split <;> simp,fun j => ?_⟩
  have h : Function.Involutive (flip (U:=U) j) := by
    intro i
    ext k
    · by_cases hk : k = j <;> simp [flip,hk]
    rfl
  refine ⟨h.toPerm _,?_,?_⟩
  · intro i
    change board J U (flip j i) j = _
    cases he : i.1 j <;> simp [board,flip,he]
  intro i k hk
  change board J U (flip j i) k = _
  simp [board,flip,hk]

lemma copies (h : Design A) (U : Type) : Design (fun i : I × U => A i.1) := by
  refine ⟨fun i j => h.signs _ _,fun j => ?_⟩
  obtain ⟨π,hj,ho⟩ := h.toggle j
  exact ⟨Equiv.prodCongr π (Equiv.refl U),fun i => hj i.1,fun i => ho i.1⟩

lemma reindex (h : Design A) (e : U ≃ I) : Design (A ∘ e) := by
  refine ⟨fun _ _ => h.signs _ _,fun j => ?_⟩
  obtain ⟨π,hj,ho⟩ := h.toggle j
  refine ⟨(e.trans π).trans e.symm,?_,?_⟩
  · intro i; simp [hj]
  intro i k hk; simp [ho _ k hk]

variable [Fintype I]

lemma gram (h : Design A) (j k : J) :
    ∑ i, A i j * A i k = if k = j then (Fintype.card I : ℤ) else 0 := by
  by_cases hk : k = j
  · subst k
    have he (i : I) : A i j * A i j = 1 := by
      rcases h.signs i j with hj|hj <;> simp [hj]
    simp [he]
  rw [ite_eq_right hk]
  obtain ⟨π,hj,ho⟩ := h.toggle j
  have he := Equiv.sum_comp π (fun i => A i j * A i k)
  simp only [hj,ho _ k hk,neg_mul,sum_neg_distrib] at he
  omega

variable [Fintype J]

def value (A : I → J → ℤ) (v : J → ℝ) (i : I) := ∑ j, (A i j : ℝ) * v j

omit [Fintype I] in
lemma switch (h : Design A) (v : J → ℝ) (j : J) :
    ∃ π : Equiv.Perm I, ∀ i,
      (A (π i) j : ℝ) = -(A i j : ℝ) ∧
      value A v (π i) = value A v i - 2 * ((A i j:ℝ) * v j) := by
  obtain ⟨π,hj,ho⟩ := h.toggle j
  refine ⟨π,fun i => ⟨by simp [hj],?_⟩⟩
  unfold value
  rw [← sub_eq_zero,sub_sub_eq_add_sub,add_sub_right_comm,← sum_sub_distrib,
    sum_eq_single_of_mem j (mem_univ _)]
  · rw [hj,Int.cast_neg]
    ring
  intro k _ hk
  rw [ho i k hk,sub_self]

lemma paired (h : Design A) (v : J → ℝ) (j : J) :
    (∑ i, (A i j:ℝ)*v j * value A v i) = Fintype.card I * (v j)^2 ∧
    (∑ i, (A i j:ℝ)*v j * value A v i ^ 3) ≤ 3 * (v j)^2 * ∑ i, value A v i ^ 2 := by
  obtain ⟨π,hπ⟩ := switch h v j
  let u := fun i => (A i j:ℝ)*v j * value A v i
  let w := fun i => (A i j:ℝ)*v j * value A v i ^ 3
  let a := fun i => value A v i ^ 2
  have h₂ (i : I) : u i + u (π i) = 2 * v j ^ 2 := by
    unfold u
    rw [(hπ i).1,(hπ i).2]
    rcases h.signs i j with e|e <;> rw [e] <;> push_cast <;> ring
  have h₄ (i : I) : w i + w (π i) + 4 * (v j)^4 =
      3 * (v j)^2 * (a i + a (π i)) := by
    unfold w a
    rw [(hπ i).1,(hπ i).2]
    rcases h.signs i j with e|e <;> rw [e] <;> push_cast <;> ring
  have e₂ := sum_congr (s₁:=univ) rfl (fun i _ => h₂ i)
  have e₄ := sum_congr (s₁:=univ) rfl (fun i _ => h₄ i)
  rw [sum_add_distrib,Equiv.sum_comp π u,sum_const,card_univ,nsmul_eq_mul] at e₂
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp π w] at e₄
  conv_rhs at e₄ => rw [← mul_sum,sum_add_distrib,Equiv.sum_comp π a]
  have hnn : 0 ≤ ∑ _i : I, (4:ℝ) * v j ^ 4 :=
    sum_nonneg fun _ _ => by positivity
  exact ⟨show ∑ i, u i = _ by linarith only [e₂],
    show ∑ i, w i ≤ 3 * (v j)^2 * ∑ i, a i by linarith only [e₄,hnn]⟩

lemma moments (h : Design A) (v : J → ℝ) :
    (∑ i, value A v i ^ 2) = Fintype.card I * (∑ j, v j ^ 2) ∧
    ∑ i, value A v i ^ 4 ≤ 3 * (Fintype.card I : ℝ) * (∑ j, v j ^ 2)^2 := by
  have h₂ : ∑ i, value A v i ^ 2 = Fintype.card I * ∑ j, v j ^ 2 := by
    rw [mul_sum]
    simp_rw [← (fun j => (paired h v j).1)]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_mul,sq]
    rfl
  refine ⟨h₂,?_⟩
  have h₄ := sum_le_sum (s:=univ) (fun j _ => (paired h v j).2)
  rw [sum_comm,← sum_mul,← mul_sum,h₂] at h₄
  refine le_trans ?_ (h₄.trans (le_of_eq (by ring)))
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  rw [← sum_mul,pow_succ',value]

def dir (s : Finset I) (i : I) : ℤ := if i ∈ s then -1 else 1

lemma mass (s : Finset I) (r : I → ℝ) :
    ∑ i, (dir s i:ℝ) * r i = ∑ i, r i - 2 * ∑ i ∈ s, r i := by
  have he (i : I) : (dir s i : ℝ) * r i = r i - 2 * (if i ∈ s then r i else 0) := by
    by_cases hi : i ∈ s <;> simp [dir,hi]
    ring
  simp_rw [he]
  rw [sum_sub_distrib,← mul_sum,← sum_filter]
  simp

theorem definite [Nonempty I] (h : Design A) (v : J → ℝ) (hv : v ≠ 0)
    (s : Finset I) (hs : 100 * s.card ≤ Fintype.card I) :
    0 < ∑ i, (dir s i:ℝ) * value A v i ^ 2 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  let Q := ∑ j, v j ^ 2
  have hQ : 0 < Q := sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ _,sq_pos_of_ne_zero hj⟩
  have hn : 0 < (Fintype.card I:ℝ) := by positivity
  have hb : 8 * Q * (∑ i ∈ s, value A v i ^ 2) ≤
      3 * Fintype.card I * Q^2 + s.card * (16 * Q^2) := by
    have hh : ∀ a : ℝ, 8 * Q * a^2 ≤ a^4 + 16 * Q^2 := by
      intro a; nlinarith only [sq_nonneg (a^2-4*Q)]
    rw [mul_sum]
    refine (sum_le_sum (fun i _ => hh (value A v i))).trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    exact add_le_add_left ((sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun i _ _ => by positivity)).trans (moments h v).2) _
  have he : 100 * (s.card:ℝ) ≤ Fintype.card I := by exact_mod_cast hs
  rw [mass s (fun i => value A v i ^ 2),(moments h v).1]
  change 0 < Fintype.card I * Q - 2 * _
  apply pos_of_mul_pos_right _ hQ.le
  nlinarith only [hb,mul_le_mul_of_nonneg_right he (sq_nonneg Q),
    mul_pos hn (sq_pos_of_pos hQ)]

end
end SignSwitch
