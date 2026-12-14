import PacketParameters
import ProbeRank

/- Growing the common degree absorbs the logarithms of all
rational matrix dimensions, including all repeated channels. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace PacketGrowth
noncomputable section
open Classical Finset PacketParameters ChartIndex ProbeSamples
open Real (log exp)

variable {ι I α b U W : Type} [Fintype ι] [DecidableEq ι] [Fintype I]
  [Fintype b] [Fintype α] [Fintype U] [Fintype W]
  {t n C r h A c a f l d : ℕ} {ζ v H : ℝ}

lemma cheap (hl : 1 ≤ l) (hc : 0 < c)
    (ha : 0 < a) (hd : a ≤ c*(l^2)^f) :
    log a ≤ c + (f:ℝ)*(2*l) := by
  have h := Real.log_le_log (by positivity : (0:ℝ) < a) (Nat.cast_le.mpr hd)
  push_cast at h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at h
  refine h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  · linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<c)]
  push_cast
  linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<l)]

def Tall (v : ℝ) (u w d t : ℕ) :=
  v * (1 + log u + log w + log d) ≤ t

lemma tall (q : ℕ) (hq : 0 < q) (c f : ℕ) (hc : 0 < c) (v : ℝ) :
    ∃ t > 0, q ∣ t ∧ ∀ u w d : ℕ, 0 < w → w ≤ u → u ≤ c*t^f →
      0 < d → d ≤ c*t^f → Tall v u w d t := by
  obtain ⟨k,hk⟩ := exists_nat_gt (|v| * (1 + 3*((c:ℝ) + f*2)))
  have hk' : 0 < k := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hk)
  let l := q*k
  have hl := Nat.le_mul_of_pos_left k hq
  have hn : 1 ≤ l := hk'.trans_le hl
  refine ⟨l^2,by positivity,(Nat.dvd_mul_right q k).trans (dvd_pow_self l (by decide)),?_⟩
  intro u w d hw hwu hu hd hd'
  have hn' : (1:ℝ) ≤ l := by exact_mod_cast hn
  have hb := cheap hn hc (hw.trans_le hwu) hu
  have he := cheap hn hc hw (hwu.trans hu)
  have hf := cheap hn hc hd hd'
  have hg : 0 ≤ 1 + log u + log w + log d := by
    linarith [Real.log_natCast_nonneg u,Real.log_natCast_nonneg w,Real.log_natCast_nonneg d]
  unfold Tall
  refine (mul_le_mul_of_nonneg_right (le_abs_self v) hg).trans ?_
  calc
    _ ≤ |v| * ((1 + 3*((c:ℝ) + f*2))*l) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      nlinarith [Nat.cast_nonneg (α:=ℝ) c]
    _ = |v| * (1 + 3*((c:ℝ) + f*2))*l := (mul_assoc ..).symm
    _ ≤ (l:ℝ)*l :=
      mul_le_mul_of_nonneg_right (hk.le.trans (Nat.cast_le.mpr hl)) (Nat.cast_nonneg _)
    _ = _ := by rw [Nat.cast_pow,sq]

lemma order_eq (ι : Type) [Fintype ι] [DecidableEq ι] (n t : ℕ) :
    order ι n t = (2*n*slots ι)*t := by unfold order; ring

lemma order_ge (ι : Type) [Fintype ι] [DecidableEq ι] (hn : 0 < n) (t : ℕ) :
    t ≤ order ι n t := by
  rw [order_eq]
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by positivity) (slots_pos ι))

lemma combine (b c t f g : ℕ) (ht : 0 < t) :
    b*t^f ≤ (1+b+c)*t^(f+g) ∧ c*t^g ≤ (1+b+c)*t^(f+g) := by
  constructor <;> apply Nat.mul_le_mul (by omega) <;>
    apply Nat.pow_le_pow_right ht <;> omega

theorem choose (ι : Type) [Fintype ι] [DecidableEq ι] (n C A q l f g : ℕ)
    (hq : 0 < q) (v : ℝ) :
    ∃ t > 0, q ∣ t ∧ ∀ u w d : ℕ, 0 < w → w ≤ u →
      u ≤ A*(order ι n t + 1)^f →
      0 < d → d = l * (count ι C t)^g → Tall v u w d t := by
  let b := A*(2*n*slots ι+1)^f
  let c := l * (rate ι C)^g
  obtain ⟨t,ht,hqt,h⟩ := tall q hq (1+b+c) (f+g) (by omega) v
  refine ⟨t,ht,hqt,?_⟩
  intro u w d hw hwu hu hd hd'
  obtain ⟨h₁,h₂⟩ := combine b c t f g ht
  refine h u w d hw hwu (hu.trans (le_trans ?_ h₁)) hd (hd'.le.trans (le_trans ?_ h₂))
  · unfold b
    rw [order_eq,mul_assoc A,← mul_pow,add_mul,one_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  · unfold c count
    rw [mul_pow,mul_assoc]

lemma transfer (hh : Tall v a f d t) (ht : t ≤ n) (hv : 1 ≤ H) :
    v * (1 + log a + log f + log d) ≤ n * H :=
  hh.trans ((Nat.cast_le.mpr ht).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hv))

end
end PacketGrowth
