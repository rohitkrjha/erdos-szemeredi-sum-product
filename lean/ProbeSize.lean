import IntegerDigits
import IntegerScales
import ProbeMass

/- Two archimedean estimates. Block zero incurs only the cost of the
primary digits. The remaining blocks can afford auxiliary digits. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
namespace ProbeSize
noncomputable section
open Classical Finset MvPolynomial IntegralExpressions PatternProbes PivotChart
open TwoTranslations ProbeMass TaylorProbes IntegerDigits IntegerScales ModularTests

variable {ι α β I : Type} {A a K r b J T L D : ℕ} {W B : ℝ}
variable {x : α → ℤ}

lemma assemble_cost (h : Small x B) (hb : 1 ≤ B) (z : α) (d : Fin L → α) :
    Cost (plain x (assemble z d)) ((1+B)^(2*L)) := by
  rw [assemble,map_sum]
  have h1 : 1 ≤ 1+B := by linarith
  have hc (i : Fin L) :
      Cost (plain x (X (d i) * X z ^ i.val)) ((1+B)^L) := by
    rw [map_mul,map_pow]
    refine ((Cost.variable h _).mul ((Cost.variable h _).pow _)).relax ?_
    rw [mul_comm,← pow_succ]
    exact pow_le_pow_right₀ h1 i.isLt
  have h2 : (L:ℝ) ≤ (1+B)^L := by
    have he : (L:ℝ) ≤ 2^L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
    exact he.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  refine (Cost.sum (s := univ) (b := fun _ => (1+B)^L) (fun i _ => hc i)).relax ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,two_mul,pow_add]
  exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (by linarith) _)

lemma budget {a A r b J T L : ℕ} (ha : a ≤ L) (hb : b ≤ r) (hj : J ≤ T) (hp : 0 < L)
    (l : Option β) (hl : l ≠ none → A ≤ L) :
    length a A (3*r*T) (b*T) J l + 2*sizeG A l*(b*T) ≤ 10*(r+1)*T*L := by
  have hJ := hj.trans (Nat.le_mul_of_pos_right T hp)
  cases l with
  | none =>
    simp only [length,expansion,sizeG,Option.elim_none]
    nlinarith [Nat.mul_le_mul_left (3*r*T) ha]
  | some j =>
    have hA := hl (by simp)
    simp only [length,expansion,sizeG,Option.elim_some]
    have he : (A+A)*(3*r*T) + (b*T+2*J)*A + 2*A*(b*T) ≤
        (L+L)*(3*r*T) + (r*T+2*T)*L + 2*L*(r*T) := by gcongr
    linarith [Nat.zero_le (r*T*L),Nat.zero_le (T*L)]

lemma real_bound (hA : 0 < A) (hK : 0 < K) (hW : (K:ℝ) ≤ W)
    (hd : D ≤ 10*(r+1)*T*digits A K) :
    ((1:ℝ)+base W K)^D ≤ Real.exp (T * scale r A W) := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have hw : 0 ≤ W := hk.le.trans hW
  have h : (D:ℝ) ≤ 10*(r+1)*T*(2*A*K) := by
    exact_mod_cast hd.trans (Nat.mul_le_mul_left _ (digit_le hA hK))
  refine (pow_le_pow_left₀ (by positivity) (base_large hK hW).2 D).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  apply (mul_le_mul_of_nonneg_right h (show 0 ≤ 3*(W/K) by positivity)).trans
  unfold scale
  field_simp
  nlinarith [show 0 ≤ (r:ℝ)*T*A*W by positivity,show 0 ≤ (T:ℝ)*A*W by positivity]

variable {R Q : β → Type} {c : ∀ j, Chart ι (R j) (Q j)}

lemma cost {x : Alphabet ι R Q a A → ℤ} (h : Small x B) (hb : 1 ≤ B)
    (l : Option β) (E : ℕ) : Cost (plain x (multipliers (code c a A) E l))
      ((1+B)^(2*sizeG A l*E)) := by
  rw [multipliers,map_pow,pow_mul]
  apply Cost.pow
  cases l with
  | none =>
    simp only [modulus,Option.elim_none,map_one,sizeG,mul_zero,pow_zero]
    exact Cost.one
  | some j => exact assemble_cost h hb _ _

lemma bound {x : Alphabet ι R Q a A → ℤ}
    (h : ∀ i, |x i| ≤ base W K) (hK : 0 < K) (hW : (K:ℝ) ≤ W)
    (hb : b ≤ r) (hj : J ≤ T) (hL : 0 < L)
    (l : Option β) (ha : a ≤ digits L K) (hl : l ≠ none → A ≤ digits L K)
    (i : Row (Alphabet ι R Q a A) (length a A (3*r*T) (b*T) J)) (q : Exp (Alphabet ι R Q a A) J) :
    |(probes (length a A (3*r*T) (b*T) J) J (multipliers (code c a A) (b*T)) x l i q:ℝ)| ≤
      Real.exp (T*scale r L W) := by
  have h' : Small x (base W K) := by intro j; exact_mod_cast h j
  have hp : (1:ℝ) ≤ base W K := by exact_mod_cast pos W K
  rw [probes,Matrix.of_apply]
  split_ifs with he
  · subst l
    refine (entry_bound h' (by positivity) _ (cost h' hp _ _) _ _ i.2.property).trans ?_
    rw [← pow_add]
    exact real_bound hL hK hW (budget ha hb hj (Nat.succ_pos _) _ hl)
  simpa using (Real.exp_pos (T*scale r L W)).le

lemma divisibility {C : Code α c} (j : β)
    {D : Option β → ℕ} (i : Row α D) (q : Exp α J) :
    (eval x (C.G j))^(b*T-J) ∣ probes D J (multipliers C (b*T)) x (some j) i q := by
  rw [probes,Matrix.of_apply]
  split_ifs
  · exact entry_dvd x (C.G j) i.2.val q.val _ _ q.property
  exact dvd_zero _

end
end ProbeSize
