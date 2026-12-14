import FreeRows
import IntegerScales
import IntegerDigits

/- Selecting finitely many independent samples with gaps in their heights. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace SpacedRows
noncomputable section
open Classical Finset ScaledRows FreeRows IntegerRows IntegerScales
open ResidueCharts PatternModuli IntegerDigits IntegralExpressions PatternProbes MvPolynomial

variable {I ι : Type} [Fintype I] [Nonempty I]
variable {m M d A K b n B N : ℕ} {W θ Λ H : ℝ}

lemma sequence (P : ℝ → Prop) (h : ∀ u : ℝ, ∃ w, u ≤ w ∧ P w)
    (hu : 0 ≤ H) (hl : 1 ≤ Λ) (N : ℕ) :
    ∃ w : Fin N → ℝ, (∀ i, H ≤ w i ∧ P (w i)) ∧
      ∀ i j, i < j → Λ*w i ≤ w j := by
  choose f hf hp using h
  let w : ℕ → ℝ := Nat.rec (f H) (fun _ t => f (Λ*t))
  have hw (i) : H ≤ w i ∧ P (w i) := by
    induction i with
    | zero => exact ⟨hf _,hp _⟩
    | succ i hi =>
      exact ⟨(hi.1.trans (le_mul_of_one_le_left (hu.trans hi.1) hl)).trans (hf _),hp _⟩
  have hstep (i) : Λ*w i ≤ w (i+1) := hf _
  have hm : Monotone w := monotone_nat_of_le_succ fun i =>
    (le_mul_of_one_le_left (hu.trans (hw i).1) hl).trans (hstep i)
  exact ⟨fun i => w i.val,fun i => hw i.val,fun i j hij =>
    (hstep i.val).trans (hm (show i.val+1 ≤ j.val from hij))⟩

lemma finite [Finite ι] {P : (ι → ℤ) → Prop} (h : ∀ v, P v → ∀ j, |(v j:ℝ)| ≤ W) :
    {v | P v}.Finite := by
  obtain ⟨n,hn⟩ := exists_int_gt W
  apply (Set.Finite.pi (fun _ : ι => Set.finite_Icc (-n) n)).subset
  intro v hv
  have ht (j) : |v j| ≤ n := by exact_mod_cast (h v hv j).trans hn.le
  exact fun j _ => abs_le.mp (ht j)

def Good (m d n M A B : ℕ) (θ W : ℝ) :=
  ∃ S : Row m → Prop, Tests S B ∧ (∀ a, S a → ∀ j, |(a j:ℝ)| ≤ Real.exp (A*W)) ∧
    Strong S d n M W θ

lemma get (h : RichRows m d n M A θ) (B : ℕ) (u : ℝ) :
    ∃ w : ℝ, u ≤ w ∧ Good m d n M A B θ w := by
  obtain ⟨k,hk⟩ := exists_nat_gt u
  obtain ⟨w,hw,S,hS,hb,hs⟩ := h (max k B)
  exact ⟨w,hk.le.trans ((Nat.cast_le.mpr (le_max_left k B)).trans hw),S,
    fun p hp => hS p (hp.trans (le_max_right k B)),fun a ha => (hb a ha).2,hs⟩

abbrev many (I : Type) [Fintype I] (M m A n K : ℕ) :=
  Alphabet (Address I m) (@Used I _ M) (Columns (I := I) (M := M) m) (digits A K) (digits (aux A n) K)

variable (hk : 2*(8*b+16+(M+m+1)) ≤ Fintype.card I)

abbrev charts (hk : 2*(8*b+16+(M+m+1)) ≤ Fintype.card I) :=
  fun ν : Pattern I M => ResidueCharts.chart m ν hk

abbrev packet (hk : 2*(8*b+16+(M+m+1)) ≤ Fintype.card I) (A n K : ℕ) :=
  code (charts hk) (digits A K) (digits (aux A n) K)

omit [Nonempty I] in
lemma pack {v : Address I m → ℤ}
    {g : Pattern I M → ℕ} {w : Pattern I M → Fin m → ℤ} {t : Pattern I M → Fin M → ℤ}
    (hK : 0 < K) (hW : (K:ℝ) ≤ W) (hm : (m:ℝ)+2 ≤ W)
    (hv : ∀ i, |(v i:ℝ)| ≤ Real.exp (A*W))
    (h : Matches v g w t) (hg : ∀ ν, Real.log (g ν) ≤ n*W) :
    ∃ x : many I M m A n K → ℤ, (∀ i, |x i| ≤ base W K) ∧ ExactAt (packet hk A n K) x ∧
      values (packet hk A n K).V x = v ∧ ∀ ν, eval x ((packet hk A n K).G ν) = (g ν:ℤ) := by
  choose y hy he using Matches.solve hk h
  have hl (ν) : |(g ν:ℤ)| < (base W K:ℤ)^digits (aux A n) K :=
    aux_fits hK hW (Int.natCast_pos.mpr (h.pos ν)) (by simpa using hg ν) A
  refine encode (c := charts hk) (pos W K) v (fun ν => g ν)
    (fun ν => ResidueCharts.slope m ν (w ν) (t ν)) y hy (fun i => fits hK hW (hv i)) hl ?_ ?_
  · intro ν j
    exact lt_of_le_of_lt ((h.slope_small ν j).trans (le_abs_self _)) (hl ν)
  intro ν i
  exact aux_fits' hK hW hm (residual_bound (Real.exp_pos _).le hv h i (he ν i)) n

open LabelSelection

variable {U s T : ℕ}
def Collection (hk : 2*(8*(b+4+1)+16+(M+m+1)) ≤ Fintype.card I) (A n d K N s T : ℕ) (θ W Λ : ℝ) :=
  ∃ (u : Fin N → ℝ) (x : Fin N → many I M m A n K → ℤ) (g : Fin N → Pattern I M → ℕ),
    (∀ i, W ≤ u i ∧ (K:ℝ) ≤ u i) ∧
    (∀ i j, i < j → Λ*u i ≤ u j) ∧
    (∀ i j, |x i j| ≤ base (u i) K) ∧
    (∀ i, ExactAt (packet hk A n K) (x i)) ∧
    (∀ i ν, eval (x i) ((packet hk A n K).G ν) = (g i ν:ℤ)) ∧
    (∀ i ν, 0 < g i ν) ∧
    (∀ i, n*θ^2*u i ≤ 2*d*Real.log (univ.lcm (g i) : ℕ)) ∧
    Often (fun p _ k _ _ _ => Core (charts hk) s T (b+4)
      (fun i => values (packet hk A n K).V (x i)) p k)

theorem collect (h : RichRows m d n M A θ)
    (hk : 2*(8*(b+4+1)+16+((M+1)^d+m+1)) ≤ Fintype.card I) :
    ∃ s T : ℕ, 0 < s ∧ s+1 ≤ T ∧
      ∀ K N : ℕ, 0 < K → ∀ W Λ : ℝ, 0 < W → 1 ≤ Λ →
      Collection hk A n d K N s T θ W Λ := by
  obtain ⟨s,T,B,hs,ht,hsamp⟩ := LabelSelection.select (b := b+4) (charts hk) (fun ν => enough ν hk)
  refine ⟨s,T,hs,ht,?_⟩
  intro K N hK W Λ hw hl
  obtain ⟨u,hu,hu'⟩ := sequence _ (get h B)
    (le_max_of_le_left (b := W) (c := max (K:ℝ) (m+2)) hw.le) hl N
  choose S hS hv hr using fun i => (hu i).2
  have h0 (i) : W ≤ u i ∧ (K:ℝ) ≤ u i ∧ (m:ℝ)+2 ≤ u i := by
    simpa only [max_le_iff] using (hu i).1
  have h1 (i) : {v | product (I := I) (S i) v}.Finite :=
    finite (W := Real.exp (A*u i)) fun v hs k => hv _ _ (hs k.1) k.2
  obtain ⟨v,hv',hc⟩ := hsamp (Fin N) _ h1 (fun i => power (hS i))
  choose g w t he hg hd using fun i => hr i I (fun j k => v i (j,k)) (hv' i)
  have hm (i) : Matches (v i) (g i) (w i) (t i) := he i
  have hb (i) (k : Address I m) : |(v i k:ℝ)| ≤ Real.exp (A*u i) := hv _ _ (hv' i k.1) k.2
  choose x hx he' hvx hg' using fun i =>
    pack hk hK (h0 i).2.1 (h0 i).2.2 (hb i) (hm i) (hg i)
  refine ⟨u,x,g,fun i => ⟨(h0 i).1,(h0 i).2.1⟩,hu',hx,he',hg',fun i => (hm i).pos,hd,?_⟩
  rw [show (fun i => values (packet hk A n K).V (x i)) = v from funext hvx]
  exact hc

end
end SpacedRows
