import KernelLaws
import IntegerBook
import ManyModuli

/- A finite presentation with integral coefficients. Multiplying a term
by a power of p discounts its cost. The number of terms is recorded
separately, so no spatial estimate is needed for products. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y I : Type} {p : ℕ} {ρ a b u v : ℝ}
    {H : Book S} {B : Board S X} {C : Board S Y}
    {x : X → ℤ} {y : Y → ℤ}

structure Series (X : Type) where
  J : Type
  [finite : Fintype J]
  index : J → ℕ
  term : J → X → ℤ

attribute [instance] Series.finite

def rate (p : ℕ) (ρ : ℝ) (i : ℕ) := ρ * (i * log p)

def Series.apply (p : ℕ) (s : Series X) : X → ℤ :=
  ∑ i : s.J, (p:ℤ)^s.index i • s.term i

def Budget [Finite X] (H : Book S) (p : ℕ) (ρ : ℝ) (B : Board S X)
    (x : X → ℤ) (a u : ℝ) : Prop :=
  ∃ s : Series X, x = s.apply p ∧ (Fintype.card s.J:ℝ) ≤ exp u ∧
    ∀ i, H.val B (s.term i) ≤ ↑(a + rate p ρ (s.index i))

/-- One local comparison per prime. The number of terms may be
subexponential, and no size bound on integral coefficients is needed. -/
def Plain [Finite X] (H : Book S) (p : ℕ) (ρ : ℝ) (B : Board S X) (x : X → ℤ) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    Budget H p ρ (B.pow n) (tpow x n) (n * (a+ε)) (n*ε)

variable [Finite X] [Finite Y]

lemma Budget.mono (h : Budget H p ρ B x a u) (ha : a ≤ b) (hu : u ≤ v) :
    Budget H p ρ B x b v := by
  obtain ⟨d,hx,hc,hp⟩ := h
  exact ⟨d,hx,hc.trans (Real.exp_le_exp.mpr hu),
    fun i => (hp i).trans (WithBot.coe_le_coe.mpr (by gcongr))⟩

lemma Budget.atom {i : ℕ} (hx : H.val B x ≤ ↑(a + rate p ρ i)) :
    Budget H p ρ B ((p:ℤ)^i • x) a 0 := by
  let s : Series X := ⟨Unit,fun _ => i,fun _ => x⟩
  exact ⟨s,by simp [s,Series.apply],by simp [s],fun _ => hx⟩

lemma Budget.plain (hx : H.val B x ≤ ↑a) (p : ℕ) (ρ : ℝ) :
    Budget H p ρ B x a 0 := by
  simpa only [pow_zero,one_smul] using
    Budget.atom (i:=0) (p:=p) (ρ:=ρ) (a:=a) (x:=x) (H:=H) (B:=B)
      (by simpa [rate] using hx)

lemma Budget.product (hx : Budget H p ρ B x a u) (hy : Budget H p ρ C y b v) :
    Budget H p ρ (B.prod C) (tmul x y) (a+b) (u+v) := by
  obtain ⟨s,rfl,hs,he⟩ := hx
  obtain ⟨t,rfl,ht,hf⟩ := hy
  let d : Series (X × Y) := ⟨s.J × t.J,fun z => s.index z.1+t.index z.2,
    fun z => tmul (s.term z.1) (t.term z.2)⟩
  refine ⟨d,?_,?_,?_⟩
  · funext z
    simp only [Series.apply,d,tmul_apply,Finset.sum_apply,Fintype.sum_prod_type,Finset.sum_mul_sum,
      Pi.smul_apply,smul_eq_mul,pow_add]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
  · simp only [d,Fintype.card_prod,Nat.cast_mul,Real.exp_add]
    exact mul_le_mul hs ht (Nat.cast_nonneg _) (Real.exp_pos _).le
  rintro ⟨i,j⟩
  apply le_trans (H.product (he i) (hf j))
  apply WithBot.coe_le_coe.mpr
  dsimp [d,rate]
  push_cast
  exact le_of_eq (by ring)

lemma Budget.contract (h : Budget H p ρ B x a u) (f : B.Res x C y) :
    Budget H p ρ C y a u := by
  let _ := Fintype.ofFinite X
  obtain ⟨s,rfl,hs,hp⟩ := h
  obtain ⟨k,hk,he⟩ := (Board.res_iff ..).mp f
  let d : Series Y := ⟨s.J,s.index,fun i y => ∑ x, s.term i x * k (x,y)⟩
  refine ⟨d,?_,hs,fun i => (H.contract ?_).trans (hp i)⟩
  · funext z
    simp only [he,d,Series.apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,
      Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  rw [Board.res_iff]
  exact ⟨k,hk,fun _ => rfl⟩

lemma Plain.mono (h : Plain H p ρ B x a) (ha : a ≤ b) : Plain H p ρ B x b := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.mono (by gcongr) le_rfl

lemma Plain.move (h : Plain H p ρ B x a) (hr : B.Res x C y) : Plain H p ρ C y a := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.contract (hr.pow _)

end
end Ledger
