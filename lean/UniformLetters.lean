import LetterEstimates

/- Chapter 7. Select the common loss bound before the desired accuracy. The latter determines a common precision and a common bound on the secondary rate. -/
set_option autoImplicit false
set_option maxHeartbeats 1770000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable {e : ℕ × Tile S} {D : Finset (ℕ × Tile S)} {H G : Graded S}
  {A B K E δ γ ε t τ : ℝ} {s m : ℕ}

def Ready (D : Finset (ℕ × Tile S)) (g : Stretch i) (C : Menu S) (w : ℕ) (K : ℝ) :=
  1 ≤ K ∧ ∀ e ∈ D, ∃ A s k, Plenty g C w e A s k ∧ A ≤ K

lemma ready {W : Menu R} (h : Backed g W C (-32*w) w)
    (q : ∀ e ∈ D, Available i W e) : ∃ K, Ready D g C w K := by
  choose A s k t using fun e : ↥D => available_plenty h (q _ e.property)
  obtain ⟨K,u⟩ := uniform A
  refine ⟨max 1 K,le_max_left ..,fun e he => ?_⟩
  exact ⟨_,_,_,t ⟨e,he⟩,(u _).trans (le_max_right ..)⟩

def Uniform (D : Finset (ℕ × Tile S)) (g : Stretch i) (C : Menu S) (w : ℕ)
    (K B E δ : ℝ) :=
  1 ≤ K ∧ B ≤ E ∧ 0 ≤ E ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ e ∈ D,
    ∃ A s k, Plenty g C w e A s k ∧ A ≤ K ∧ B*e.1 ≤ E ∧ δ*s ≤ 1

lemma Ready.uniform (h : Ready D g C w K) (B : ℝ) :
    ∃ E δ, Uniform D g C w K B E δ := by
  choose A s k u v using fun e : ↥D => h.2 e e.property
  obtain ⟨a,ha⟩ := Ledger.Lift.uniform (fun e : ↥D => (s e:ℝ))
  obtain ⟨b,hb⟩ := Ledger.Lift.uniform (fun e : ↥D => B*e.val.1)
  let E := max B (max 0 b)
  let δ := (max 1 a)⁻¹
  have z : 1 ≤ max 1 a := le_max_left ..
  have p : 0 < max 1 a := lt_of_lt_of_le zero_lt_one z
  refine ⟨E,δ,h.1,le_max_left ..,(le_max_left ..).trans (le_max_right ..),
    inv_pos.mpr p,inv_le_one_of_one_le₀ z,fun e he => ?_⟩
  let j : ↥D := ⟨e,he⟩
  refine ⟨_,_,_,u j,v j,(hb j).trans ((le_max_right ..).trans (le_max_right ..)),?_⟩
  unfold δ
  rw [inv_mul_le_iff₀ p,mul_one]
  exact (ha j).trans (le_max_right ..)

end Ledger.Lift

end

