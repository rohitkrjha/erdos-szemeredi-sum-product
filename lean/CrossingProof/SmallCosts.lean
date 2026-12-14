import CrossingProof.PanelScales

/- Chapter 8. §8.4. Bound the logarithm of each local overhead by a fixed power of the round count. No restriction on the fixed degree is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof.Scale

open Filter

lemma pow_small (d : ℕ) : ∀ᶠ s in large, s.T^d < s.B 1 := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1:ℝ)<2)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  refine eventually_comap.mpr (h.mono ?_)
  intro n a s e
  rw [s.B_one,e]
  have b : (n:ℝ)^d < 2^n := by
    simpa using (div_lt_iff₀ (by positivity : (0:ℝ) < 2^n)).mp a
  exact_mod_cast b

def Short (x : Scale → ℕ) := ∃ d : ℕ, ∀ᶠ s in large, x s ≤ 2^(s.T^d)

namespace Short
variable {x y : Scale → ℕ}
lemma tight (h : Short x) : ∀ᶠ s in large, x s ≤ 2^(s.B 1) := by
  obtain ⟨d,b⟩ := h
  filter_upwards [b,pow_small d] with s a g
  exact a.trans (Nat.pow_le_pow_right (by decide) g.le)
lemma const (k : ℕ) : Short (fun _ => k) :=
  ⟨1,by simpa only [B_one,pow_one] using large_B k⟩
lemma budget (i : ℕ) : Short (fun s => s.B i) := by
  refine ⟨2,?_⟩
  filter_upwards [large_T i] with s a
  rw [s.B_eq,pow_two]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ a)

lemma smaller (a : Short x) (h : ∀ s, y s ≤ x s) : Short y := by
  obtain ⟨d,g⟩ := a
  exact ⟨d,g.mono (fun s b => (h s).trans b)⟩

lemma pair (a : Short x) (b : Short y) : Short (fun s => max (x s + y s) (x s * y s)) := by
  obtain ⟨d,h⟩ := a
  obtain ⟨e,g⟩ := b
  refine ⟨max d e+1,?_⟩
  filter_upwards [h,g,large_T 2] with s u v t
  let m := s.T^(max d e)
  let z := 2^m
  have z2 : 2 ≤ z := Nat.le_self_pow (Nat.pow_pos s.T_pos).ne' _
  have hx : x s ≤ z := u.trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right s.T_pos (le_max_left ..)))
  have hy : y s ≤ z := v.trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right s.T_pos (le_max_right ..)))
  have ha : x s + y s ≤ z*z := by
    apply (Nat.add_le_add hx hy).trans
    rw [← two_mul]
    exact Nat.mul_le_mul_right z z2
  apply (max_le ha (Nat.mul_le_mul hx hy)).trans
  change 2^m * 2^m ≤ _
  rw [← pow_add,← mul_two,pow_succ]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ t)

lemma add (a : Short x) (b : Short y) : Short (fun s => x s + y s) :=
  (a.pair b).smaller fun _ => le_max_left ..
lemma mul (a : Short x) (b : Short y) : Short (fun s => x s * y s) :=
  (a.pair b).smaller fun _ => le_max_right ..
lemma power {e : ℕ} (a : Short x) (h : ∀ᶠ s in large, y s ≤ s.T^e) :
    Short (fun s => x s ^ y s) := by
  obtain ⟨d,g⟩ := a
  refine ⟨d+e,?_⟩
  filter_upwards [g,h] with s u v
  rw [pow_add,pow_mul]
  exact (Nat.pow_le_pow_left u _).trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) v)
lemma pow (a : Short x) (n : ℕ) : Short (fun s => x s ^ n) :=
  a.power (e:=1) (by simpa using large_T n)
lemma powT (a : Short x) : Short (fun s => x s ^ s.T) := a.power (e:=1) (by simp)
end Short

end SumProductProof.Scale

end

