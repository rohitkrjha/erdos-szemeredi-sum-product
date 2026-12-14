import RepeatedLetter
import PolynomialAllowance
import ShortBlock
import LongBlock

/- Chapter 7. Use an unrounded map for each short remainder. Use the two-branch representation with any requested positive rate for sufficiently long repetitions of one letter. -/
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

lemma per_length {b a : ℝ} (ha : 0 ≤ a) (h : b ≤ a) (hn : 0 < n) : b ≤ a*n :=
  h.trans (le_mul_of_one_le_right ha (by exact_mod_cast hn))

lemma Plenty.leftover (h : Plenty g C w e A s k) (hw : 0 < w) (hK : A ≤ K) (d : ℕ) (B : ℝ) :
    ∃ H, Rated H C (tax g) ∧ ∃ b, Model H d w g.γ K B e.1 e.2 (b*e.1) (b*e.1) (K*e.1) := by
  obtain ⟨X,F,P,f,V,eV,M,_⟩ := h.2 1 one_pos K hK
  let r := (Fintype.card M.L.J:ℝ)
  have hr : 0 ≤ r := by unfold r; positivity
  have t : Terms M.L.J r := by
    change r ≤ exp r
    linarith [Real.add_one_le_exp r]
  obtain ⟨H,hH,b,u⟩ := M.short hw d B hr t
  let c := max r b
  have hc := hr.trans (le_max_left r b)
  refine ⟨H,hH,c,?_⟩
  rw [eV,pow_one,one_mul] at u
  exact u.enlarge (Finset.Subset.refl _)
    (per_length hc (le_max_right ..) h.1) (per_length hc (le_max_left ..) h.1) le_rfl

lemma Plenty.repeated (h : Plenty g C w e A s k) (hw : 0 < w) (hK : A ≤ K) (hk : 1 ≤ K)
    (he : 0 ≤ E) (hB : B*e.1 ≤ E) (hs : δ*s ≤ 1) (ht : 0 < τ)
    (q : ∀ᶠ l : ℕ in atTop, ∃ m, Errors d l m E δ) :
    ∀ᶠ l : ℕ in atTop, ∃ H, Rated H C (tax g) ∧ ∃ b,
      Model H d w g.γ K B (l*e.1) (e.2^l) (b*↑(l*e.1)) (τ*↑(l*e.1)) 0 := by
  filter_upwards [q,eventually_gt_atTop 0,polynomial_count (by norm_num : (0:ℝ)<1) d k,
    polynomial_count ht 1 k,fixed_count ht 2,fixed_count ht ((1+(d+1)^s:ℕ):ℝ)]
    with l qm hl c j a r
  obtain ⟨m,hm⟩ := qm
  obtain ⟨X,F,P,f,V,eV,M,hd,hh⟩ := h.2 l hl K hK
  have z : (Fintype.card M.L.J:ℝ) ≤ (l+1:ℝ)^k := by exact_mod_cast hh
  have m0 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (show (l:ℝ) ≤ ↑(l*e.1) by exact_mod_cast Nat.le_mul_of_pos_right l h.1) ht.le)
  rw [one_mul] at c j
  rw [← hd] at r hs
  obtain ⟨H,hH,b,u⟩ := M.long (B:=B) hw hk he
    (by rw [Nat.cast_mul];linarith only [mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α:=ℝ) l)])
    hm hs ((mul_le_mul_of_nonneg_left z (Nat.cast_nonneg d)).trans c) (z.trans (j.trans m0))
    (a.trans m0) (r.trans m0)
  rw [eV] at u
  exact ⟨H,hH,max 0 b,u.enlarge (Finset.Subset.refl _)
    (per_length (le_max_left ..) (le_max_right ..) (mul_pos hl h.1)) le_rfl le_rfl⟩

end Ledger.Lift

end

