import WittEncoding

/- Representing the pullback of one distribution, including
its linear coefficients and its action at arbitrary points. -/
set_option autoImplicit false
set_option maxHeartbeats 1120000
namespace EncodedTests
noncomputable section
open Classical Finset MvPolynomial SignedWeights PivotEnergy
  DistributionBasis DistributionDegrees WittDual WittEvaluation JetBounds WittEncoding
open SlotCounts (Expn Slot wt)
open Finsupp (weight)

variable {I J K : Type} [Fintype I] [Fintype J] [Field K] [Infinite K]
  {s p D : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p] {A : I → J → ℤ}

def Layer {α : Type} (w : α → ℕ) (d : ℕ) (f : MvPolynomial α K) :=
  ∀ x ∈ f.support, weight w x = d

lemma pure_test (u : Scalar I s K) (j : Slot J s) (A : I → J → ℤ)
    (hu : u ∈ through I s p (wt p j) K)
    (he : ∀ f ∈ through I s p (wt p j) K,
      pairing p K u f = (pull p s K A f).coeff (key p j)) :
    Layer (wt p) (wt p j) u := by
  intro x hx
  have hd : wt p j < p^(s+1) :=
    Nat.pow_lt_pow_right (Fact.out : Nat.Prime p).one_lt j.2.isLt
  obtain ⟨y,hy,hn⟩ := DualSupport.on_left hd hu hx
  rw [he _ (basis_mem K (hy.le.trans (belongs.mp hu x hx)))] at hn
  exact hy.symm.trans ((pull_grade p A (mem_support_iff.mpr hn)).symm.trans (key_weight p j))

omit [Fintype I] [PerfectRing K p] in
lemma extend (u : Scalar I s K) (j : Slot J s) (A : I → J → ℤ)
    (hu : u ∈ through I s p (wt p j) K)
    (he : ∀ f ∈ through I s p (wt p j) K,
      pairing p K u f = (pull p s K A f).coeff (key p j)) (f : Scalar I s K) :
    pairing p K u f = (pull p s K A f).coeff (key p j) := by
  have hm (x : Expn I s) (c : K) :
      pairing p K u (c • mon K x) = (pull p s K A (c • mon K x)).coeff (key p j) := by
    rw [map_smul,map_smul,coeff_smul]
    rcases le_or_gt (weight (wt p) x) (wt p j) with hx|hx
    · rw [he _ (basis_mem K hx)]
    have hn : key p j ∉ (pull p s K A (mon K x)).support :=
      fun ha => hx.ne ((key_weight p j).symm.trans (pull_grade p A ha))
    rw [too_large hu hx,notMem_support_iff.mp hn]
  rw [raw f,map_sum,map_sum,coeff_sum]
  exact sum_congr rfl fun x _ => hm _ _

theorem symbols (p s : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (A : I → J → ℤ) :
    ∃ E : Slot J s → Scalar I s K,
      (∀ i, Layer (wt p) (wt p i) (E i)) ∧
      (∀ i j t, (E (j,t)).coeff (Finsupp.single (i,t) 1) = (A i j : K)) ∧
      ∀ j f, pairing p K (E j) f = (pull p s K A f).coeff (key p j) := by
  have ht (j : Slot J s) : ∃ u ∈ through I s p (wt p j) K,
      ∀ f ∈ through I s p (wt p j) K,
        pairing p K u f = (pull p s K A f).coeff (key p j) := by
    have hd : wt p j < p^(s+1) :=
      Nat.pow_lt_pow_right (Fact.out : Nat.Prime p).one_lt j.2.isLt
    exact expression hd ((lcoeff K (key p j)).comp (pull p s K A).toLinearMap)
  choose E hE he using ht
  have hh := fun j => extend (E j) j A (hE j) (he j)
  refine ⟨E,fun j => pure_test _ j A (hE j) (he j),?_,hh⟩
  intro i j t
  rw [← first_part p,hh,first_image]

omit [Fintype I] [PerfectRing K p] [CharP K p] in
lemma derivative (A : I → J → ℤ) (j : Slot J s) (u : Scalar I s K)
    (he : ∀ f, pairing p K u f = (pull p s K A f).coeff (key p j)) (f : Scalar I s K) :
    jet p (key p j) (pull p s K A f) = pull p s K A (action p K u f) := by
  apply run_ext p
  intro z
  rw [at_jet,WittEncoding.translate,← he,pull_at,← shift_null,displace]
  rfl

end
end EncodedTests
