import WittDual

/- Detecting the grades of a function or distribution from
the monomial tests on which it does not vanish. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
namespace DualSupport
noncomputable section
open Classical Finset MvPolynomial SignedWeights PivotEnergy
  DistributionBasis DistributionDegrees WittDual
open SlotCounts (Expn Slot wt)
open Finsupp (weight)

variable {I K : Type} [Field K] {s p D : ℕ} [Fact p.Prime]
  {u f : Scalar I s K} {x : Expn I s}

abbrev Form (I : Type) (s : ℕ) (K : Type) [Field K] :=
  Scalar I s K →ₗ[K] Scalar I s K →ₗ[K] K

def extract (v : Slot I s → ℤ) (b : ℤ) (f : Scalar I s K) :=
  ∑ x ∈ f.support, if weight v x = b then f.coeff x • mon K x else 0

lemma keep (v : Slot I s → ℤ) (f : Scalar I s K) (hx : x ∈ f.support) :
    extract v (weight v x) f ≠ 0 := by
  intro he
  have hh := congrArg (fun g : Scalar I s K => g.coeff x) he
  change (extract v (weight v x) f).coeff x = 0 at hh
  rw [extract,coeff_sum,sum_eq_single_of_mem x hx] at hh
  · rw [ite_eq_left rfl,mon,coeff_smul,coeff_monomial,ite_eq_left rfl,smul_eq_mul,mul_one] at hh
    exact mem_support_iff.mp hx hh
  intro y _ hy
  split
  · rw [mon,coeff_smul,coeff_monomial,ite_eq_right hy,smul_zero]
  rfl

omit [Fact p.Prime] in
lemma cut (v : Slot I s → ℤ) (b : ℤ) (h : f ∈ through I s p D K) :
    extract v b f ∈ through I s p D K := by
  apply Submodule.sum_mem
  intro x hx
  split
  · exact Submodule.smul_mem _ _ (basis_mem K (belongs.mp h _ hx))
  exact Submodule.zero_mem _

omit [Fact p.Prime] in
lemma find (G : Form I s K) (v : Slot I s → ℤ)
    (hG : ∀ y z, G (mon K y) (mon K z) ≠ 0 → weight v y = weight v z)
    (hT : Function.Injective (G.compl₁₂ (through I s p D K).subtype
      (through I s p D K).subtype).flip)
    (hf : f ∈ through I s p D K) (hx : x ∈ f.support) :
    ∃ y, weight v y = weight v x ∧ G (mon K y) f ≠ 0 := by
  by_contra! he
  have hb (y : Expn I s) : G (mon K y) (extract v (weight v x) f) = 0 := by
    rw [extract,map_sum]
    by_cases hy : weight v y = weight v x
    · refine Eq.trans ?_ (he y hy)
      conv_rhs => rw [raw f,map_sum]
      apply sum_congr rfl
      intro z _
      split
      · rfl
      rename_i hn
      have hz : G (mon K y) (mon K z) = 0 :=
        Classical.byContradiction fun hh => hn ((hG y z hh).symm.trans hy)
      rw [map_zero,map_smul,hz,smul_zero]
    apply sum_eq_zero
    intro z _
    split
    · rename_i hz
      have hn : G (mon K y) (mon K z) = 0 := Classical.byContradiction fun hh => hy ((hG y z hh).trans hz)
      rw [map_smul,hn,smul_zero]
    rw [map_zero]
  apply keep v f hx
  let H := G.compl₁₂ (through I s p D K).subtype (through I s p D K).subtype
  let z : Domain I s p D K := ⟨_,cut v (weight v x) hf⟩
  have hz : H.flip z = H.flip 0 := by
    rw [map_zero]
    apply LinearMap.ext
    intro u
    change G u.val (extract v (weight v x) f) = 0
    rw [raw u.val,map_sum,LinearMap.sum_apply]
    apply sum_eq_zero
    intro y _
    rw [map_smul,LinearMap.smul_apply,hb,smul_zero]
  exact congrArg Subtype.val (hT hz)

variable [Fintype I] [Infinite K] [CharP K p] [PerfectRing K p]

lemma left (hd : D < p^(s+1)) (h : u ∈ through I s p D K) (hx : x ∈ u.support)
    (a : I → ℤ) :
    ∃ y, weight (score p a) y = weight (score p a) x ∧ pairing p K u (mon K y) ≠ 0 :=
  find (pairing p K).flip (score p a) (fun _ _ he => (equal_score a he).symm)
    (dual_full hd).1 h hx

lemma right (hd : D < p^(s+1)) (h : f ∈ through I s p D K) (hx : x ∈ f.support)
    (a : I → ℤ) :
    ∃ y, weight (score p a) y = weight (score p a) x ∧ pairing p K (mon K y) f ≠ 0 :=
  find (pairing p K) (score p a) (fun _ _ he => equal_score a he)
    (full hd).1 h hx

lemma on_left (hd : D < p^(s+1)) (h : u ∈ through I s p D K) (hx : x ∈ u.support) :
    ∃ y, weight (wt p) y = weight (wt p) x ∧ pairing p K u (mon K y) ≠ 0 := by
  obtain ⟨y,he,hn⟩ := left hd h hx (fun _ => 1)
  change weight (deg p) y = weight (deg p) x at he
  rw [w_deg,w_deg,Nat.cast_inj] at he
  exact ⟨y,he,hn⟩

lemma on_right (hd : D < p^(s+1)) (h : f ∈ through I s p D K) (hx : x ∈ f.support) :
    ∃ y, weight (wt p) y = weight (wt p) x ∧ pairing p K (mon K y) f ≠ 0 := by
  obtain ⟨y,he,hn⟩ := right hd h hx (fun _ => 1)
  change weight (deg p) y = weight (deg p) x at he
  rw [w_deg,w_deg,Nat.cast_inj] at he
  exact ⟨y,he,hn⟩

end
end DualSupport
