import PriceWindowPenalty

/- Two prices separated at the designated point and compatible with every unnormalized tariff. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
open scoped Pointwise
variable {S : Type} {p q : Tariff S} {C D U X Y : Menu S} {c t δ : ℝ} {V : Tariff S → Prop}
variable {R L : Menu S}

structure Gate (p : Tariff S) (R L : Menu S) (t : ℝ) (V : Tariff S → Prop) where
  C : Menu S
  D : Menu S
  Y : Menu S
  k : ℕ
  pos : 0 < k
  separate : p Y < p D
  included : ∀ q : Tariff S, q C ≤ q Y
  bounds : ∀ q : Tariff S, (q D ≤ q C ∧ q C + k*q L ≤ q Y) ∨
    ∃ (s : ℝ) (hs : 0 < s), V (q.scale s hs.le) ∧
        s * q D ≤ s * q C + k*(s*q R + t) ∧ s * q C + k*(s*q R + t - 2) ≤ s * q Y

lemma make_gate (h : ∀ᶠ q in around p, V q) (hu : 0 < p U) (ht : 1 ≤ t)
    (r : ∀ q : Tariff S, q R ≤ q U) (l : ∀ q : Tariff S, q L ≤ q U) :
    Nonempty (Gate p R L t V) := by
  obtain ⟨k,n,hk,d,y⟩ := choose_rates hu ht
  let c := ((k:ℝ) + (n+1))*p U
  obtain ⟨M,N,e,b,f⟩ := penalty hu h c
  let C := M*N
  let D := R^k * U^(n+1) * N^2
  let Y := R^k * U^n * M^2
  have eq (q : Tariff S) :
      q C = q M + q N ∧ q D = k*q R + (n+1:ℝ)*q U + 2*q N ∧
        q Y = k*q R + n*q U + 2*q M := by
    simp only [C,D,Y,q.times,q.power,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,and_self]
  have a (q : Tariff S) : q C ≤ q Y := by
    linarith only [(eq q).1,(eq q).2.2,b q,
      mul_nonneg (Nat.cast_nonneg k) (q.positive R),mul_nonneg (Nat.cast_nonneg n) (q.positive U)]
  have g (q : Tariff S) (z : q N + ((k:ℝ)+(n+1))*q U ≤ q M) :
      q D ≤ q C ∧ q C + k*q L ≤ q Y := by
    obtain ⟨eC,eD,eY⟩ := eq q
    constructor
    · linarith only [eC,eD,z,mul_le_mul_of_nonneg_left (r q) (Nat.cast_nonneg k)]
    linarith only [eC,eY,z,mul_le_mul_of_nonneg_left (l q) (Nat.cast_nonneg k),
      mul_nonneg (Nat.cast_nonneg n) (q.positive U),q.positive U,
      mul_nonneg (Nat.cast_nonneg k) (q.positive R)]
  refine ⟨⟨C,D,Y,k,hk,?_,a,?_⟩⟩
  · linarith only [(eq p).2.1,(eq p).2.2,e,hu]
  intro q
  rcases (q.positive U).eq_or_lt with e₀|h₀
  · exact Or.inl (g q (by simpa only [← e₀,mul_zero,add_zero] using b q))
  let s := p U/q U
  have hs : 0 < s := div_pos hu h₀
  let w := q.scale s hs.le
  have v : w U = p U := div_mul_cancel₀ _ h₀.ne'
  rcases le_total (w N + c) (w M) with big|small
  · left
    apply g
    apply (mul_le_mul_iff_right₀ hs).mp
    have w₁ : s*q U = p U := v
    change s*q N + ((k:ℝ)+(n+1))*p U ≤ s*q M at big
    rw [← w₁] at big
    linarith only [big]
  refine Or.inr ⟨s,hs,f _ v small,?_,?_⟩
  · change w D ≤ w C + k*(w R + t)
    rw [(eq w).2.1,(eq w).1,v]
    linarith only [d,b w]
  change w C + k*(w R + t - 2) ≤ w Y
  rw [(eq w).2.2,(eq w).1,v]
  linarith only [y,b w]


end
end Ledger
