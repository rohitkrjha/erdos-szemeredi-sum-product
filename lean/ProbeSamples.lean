import ProbeSize

/- Dimensions, height conditions and certificates of one probe family. -/
set_option autoImplicit false
set_option maxHeartbeats 790000
namespace ProbeSamples
noncomputable section
open Classical Finset TaylorProbes ModularTests LabelSelection

variable {α β I R D : Type} {s C K A J T b r a N : ℕ} {ζ Λ W : ℝ}
variable [Fintype α] [Fintype β] [Fintype R] [Fintype D]

structure Test (x : I → α → ℤ) (H : I → ℝ) (M : I → Option β → Matrix R D ℤ)
    (s C J A : ℕ) (ζ : ℝ) : Prop where
  dim : 0 < Fintype.card D
  ratio : Fintype.card R ≤ A * Fintype.card D
  size : Fintype.card R ≤ A * (J+1)^Fintype.card α
  separate : ∀ i l k, l ≠ k → ∀ a q u, M i l a q * M i k a u = 0
  big : ∀ i l a q, |(M i l a q:ℝ)| ≤ Real.exp (J*H i)
  small : ∀ i a q, |(M i none a q:ℝ)| ≤ Real.exp (ζ*(J*H i))
  factors : ∀ i, ∃ (e : ℕ) (g : β → ℕ), (∀ l, 0 < g l) ∧
    (∀ l a q, (g l:ℤ)^e ∣ M i (some l) a q) ∧
    2*ζ*(J*H i) ≤ e * Real.log (univ.lcm g : ℕ)
  certificates : Often (fun p _ k _ _ _ => Certified x M s (J*p^s) (C*(J*p^s)) p k)

def Batch (β : Type) [Fintype β] (x : I → α → ℤ) (H : I → ℝ)
    (s C J A : ℕ) (ζ : ℝ) : Prop :=
  ∃ (R D : Type) (_ : Fintype R) (_ : Fintype D) (M : I → Option β → Matrix R D ℤ),
    Test x H M s C J A ζ

def Separated (H : Fin N → ℝ) (W Λ : ℝ) :=
  (∀ i, W ≤ H i) ∧ ∀ i j, i < j → Λ*H i ≤ H j

def ceiling (β : Type) [Fintype β] (f L : ℕ) := Fintype.card (Option β) * (L+1)^f

lemma ceiling_pos (β : Type) [Fintype β] (f L : ℕ) : 0 < ceiling β f L := by
  unfold ceiling
  positivity

omit [Fintype D] [Fintype R] in
lemma rows {d : Option β → ℕ} {L t : ℕ} (hd : ∀ l, d l ≤ L*t) :
    Fintype.card (Row α d) ≤ ceiling β (Fintype.card α) L * (t+1)^Fintype.card α := by
  change Fintype.card (Σ l, Exp α (d l)) ≤ _
  rw [Fintype.card_sigma,ceiling,mul_assoc,← mul_pow]
  apply le_trans _ (show (∑ _l : Option β, ((L+1)*(t+1))^Fintype.card α) = _
    from by simp [smul_eq_mul]).le
  apply sum_le_sum
  intro l _
  refine ModularTests.card_le.trans (Nat.pow_le_pow_left ?_ _)
  nlinarith [hd l]

open PatternProbes
def slope (r A s J₀ : ℕ) := 10*(r+1)*((s+1)*J₀)*A

omit [Fintype β] in
lemma length_le {J₀ t : ℕ} (ha : a ≤ A) (hA : 0 < A) (hb : b ≤ r) (l : Option β) :
    length a A (3*r*((s+1)*(J₀*t))) (b*((s+1)*(J₀*t))) (J₀*t) l ≤ slope r A s J₀*t := by
  have hJ : J₀*t ≤ (s+1)*(J₀*t) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact (Nat.le_add_right _ _).trans ((ProbeSize.budget ha hb hJ hA l (fun _ => le_rfl)).trans
    (le_of_eq (by unfold slope; ring)))

lemma dimensions {J₀ t : ℕ} {d : Option β → ℕ} {L : ℕ}
    (hf : Fintype.card α ≤ J₀) (hp : 0 < J₀)
    (hd : ∀ l, d l ≤ L*t) :
    0 < Fintype.card (Exp α (J₀*t)) ∧
    Fintype.card (Row α d) ≤ ceiling β (Fintype.card α) L * Fintype.card (Exp α (J₀*t)) ∧
    Fintype.card (Row α d) ≤ ceiling β (Fintype.card α) L * (J₀*t+1)^Fintype.card α := by
  have h := card_ge (Nat.mul_le_mul_right t hf)
  have hr := rows (α := α) hd
  refine ⟨lt_of_lt_of_le (by positivity) h,hr.trans (Nat.mul_le_mul_left _ h),hr.trans ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_mul_of_pos_left t hp) _) _)

end
end ProbeSamples
