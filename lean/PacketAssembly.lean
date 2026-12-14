import PacketWitness
import PacketHeights
import PacketGrowth

/- There is no height or price comparison in this file. The integer
data below are fixed before taking any residue field. -/
set_option autoImplicit false
set_option maxHeartbeats 1120000
namespace PacketAssembly
noncomputable section
open Classical Finset ProbeSamples PacketParameters PacketHeights
  PacketWitness DyadicPlan MatrixRoutes CommonRoutes SignSwitch ProbeConversion
open WittChart (Dim)
open HubRoutes (Alphabet)
open Real (log exp)
variable {ι α b : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype b]
  {r h C n N K A J₀ : ℕ} {ζ Z β Λ v : ℝ}

structure Setup (ι : Type) [Fintype ι] [DecidableEq ι] (C r : ℕ) : Prop where
  pos : 0 < r
  degree : size ι ≤ 2^r
  tolerance : loss ι C ≤ 2^r
  box : SubsetBounds.loss ι ≤ 2^r
  corner : DyadicPlan.price ι (size ι) ≤ 2^r

lemma initial (hs : Setup ι C r) {t : ℕ} (ht : 0 < t) :
    RouteMoves.Start ι (plan ι C ht) r :=
  ⟨hs.pos,hs.degree,hs.tolerance,hs.box,hs.corner⟩

structure Output (ι b α : Type) [Fintype ι] [DecidableEq ι] [Fintype b] [Fintype α]
    (C r h n N : ℕ) (ζ Z β Λ v : ℝ) where
  A : ℕ
  apos : 0 < A
  aspect : A ≤ n
  J : ℕ
  jpos : 0 < J
  H : Fin N → ℝ
  hp : ∀ i, 1 ≤ H i
  sep : ∀ i j, i < j → Λ * H i ≤ H j
  x : Fin N → α → ℤ
  U : Type
  W : Type
  [finU : Fintype U]
  [finW : Fintype W]
  S : Fin N → Option b → Matrix U W ℤ
  test : Test x H S (Dim ι) C J A ζ
  d : ℕ
  dp : 0 < d
  left : Fin d → Alphabet ι r
  right : Fin d → Alphabet ι (unitSize r h)
  uniformL : UniformLists.Uniform left
  uniformR : UniformLists.Uniform right
  R : Fin N → Fin n → Matrix (Fin d) (Fin d) ℤ
  regular : ∀ i j, (R i j).det ≠ 0
  small : ∀ i j y x, |(R i j y x:ℝ)| ≤ exp (Z * (J * H i)/(4*n))
  tall : ∀ i, v * (1 + log (Fintype.card U) + log (Fintype.card W) + log d) ≤ J * H i
  packets : ∀ l : ℕ, ∃ p > l, ∃ _ : Fact p.Prime,
    property ι C r h p β S none R left right

attribute [instance] Output.finU Output.finW

def allowed (α b : Type) [Fintype α] [Fintype b] (s C A J₀ K N r h : ℕ) (ζ Λ : ℝ) :=
  ∃ (x : Fin N → α → ℤ) (H : Fin N → ℝ),
    Separated H (max 1 (PacketHeights.floor α K r h)) Λ ∧
    (∀ i j, |(x i j:ℝ)| ≤ exp (3*(H i/K))) ∧
    ∀ t : ℕ, 0 < t → Batch b x H s C (J₀*t) A ζ

theorem supply [Nonempty α] (hs : Setup ι C r)
    (hn : 0 < n) (hz : 0 < N) (ha : 0 < A) (hA : A ≤ n)
    (hk : 0 < K) (hj : 0 < J₀)
    (hb : (budget ι C r h:ℝ) ≤ Z*K)
    (hm : β * limit ι C ≤ 1)
    (ht : ∃ B : Fin n → α → ℤ, Design B)
    (hd : allowed α b (Dim ι) C A J₀ K N r h ζ Λ) (v : ℝ) :
    Nonempty (Output ι b α C r h n N ζ Z β Λ v) := by
  obtain ⟨x,H,hH,hx,hbatch⟩ := hd
  have hp (i) : 1 ≤ H i := (le_max_left ..).trans (hH.1 i)
  obtain ⟨B,hB⟩ := ht
  obtain ⟨m,hav,hfee⟩ := prepare ι hs.pos hk hB
    (fun i => (le_max_right ..).trans (hH.1 i)) hx
  let q := J₀ * multiple r h m
  have hq : 0 < q := Nat.mul_pos hj (multiple_pos ..)
  obtain ⟨t,htp,hdiv,dim⟩ := PacketGrowth.choose ι n C A q (leading ι (size ι) r h m)
    (Fintype.card α) (power ι h m) hq v
  let J := order ι n t
  have hJ : t ≤ J := PacketGrowth.order_ge ι hn t
  have hJ' : J₀ ∣ J := by
    unfold J
    rw [PacketGrowth.order_eq]
    exact ((Nat.dvd_mul_right ..).trans hdiv).trans (Nat.dvd_mul_left ..)
  have hbatch' : Batch b x H (Dim ι) C J A ζ := by
    have hjp := htp.trans_le hJ
    obtain ⟨j,hj'⟩ := hJ'
    rw [hj'] at hjp ⊢
    exact hbatch j (Nat.pos_of_mul_pos_left hjp)
  obtain ⟨U,W,fu,fw,S,htest⟩ := hbatch'
  have hdiv' : multiple r h m ∣ (plan ι C htp).q :=
    ((Nat.dvd_mul_left ..).trans hdiv).trans (Nat.dvd_mul_left ..)
  obtain ⟨d,hp',he,⟨s⟩⟩ := finite_system (initial hs htp) hdiv' hav
  have hdim := dim _ _ d htest.dim (ProbeRank.size htest ⟨0,hz⟩) htest.size hp' he
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨{
    A := A
    apos := ha
    aspect := hA
    J := J
    jpos := htp.trans_le hJ
    H := H
    hp := hp
    sep := hH.2
    x := x
    U := U
    W := W
    S := S
    test := htest
    d := d
    dp := hp'
    left := s.start
    right := s.hub
    uniformL := s.input
    uniformR := s.output
    R := matrix s
    regular := fun i j => (bounded s i j).det
    small := ?_
    tall := fun i => PacketGrowth.transfer hdim hJ (hp i)
    packets := ?_
  }⟩
  · intro i j y z
    exact (entry (bounded s i j) y z).trans (Real.exp_le_exp.mpr
      (exact_fee hk hn (zero_le_one.trans (hp i)) hb (hfee i)))
  intro l
  have htest' := htest
  change Test _ _ _ _ _ (order ι n t) _ _ at htest'
  rw [← Fintype.card_fin n] at htest'
  exact PacketWitness.often htp s hB hm htest' l

end
end PacketAssembly
