import CrossingProof.TrimAlphabet
import CrossingProof.PanelScales
import CrossingProof.ModuloTwo

/- Chapter 8. §8.4. A common library and tests for arbitrary repeated occurrences. The extra bounds state explicitly that the dimension is linear in T and record charges are polynomial in the address length. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Grammar

structure Tiny {b : ℕ} {D : Type} (L : Kit b D) (width height : ℕ) : Prop where
  records : Nat.card L.R ≤ 2^width
  finiteKey : Finite L.K
  alphabet : Nat.card L.K ≤ 2^width
  charge : ∀ r d, |L.charge r d| ≤ 2^height

structure Compression (s : Scale) (z t : ℕ) {A : Type} {b : A → ℕ}
    (S : ∀ a, Slab (b a)) where
  D : Type
  [finite : Finite D]
  dim : Nat.card D ≤ s.B 1
  costGate : CostGate D
  slope : ∀ d, |costGate.slope d| ≤ 1
  limit : ∀ d, |costGate.limit d| ≤ s.D
  kit : ∀ a, Kit (b a) D
  tiny : ∀ a, Tiny (kit a) (s.B (t+100)) (s.B 1)
  near {I : Type} [Fintype I] (a : I → A) (h : ∑ i, b (a i) ≤ s.N*s.B z)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
    Near (err (s.N*s.B z*s.B 1)) ((2:ℝ)^j * ((∏ i, (S (a i)).value (x i) : ℤ) : ℝ))
      (bundleValue (fun i => kit (a i)) costGate x j)
  bounds {I : Type} [Fintype I] (a : I → A) (h : ∑ i, b (a i) ≤ s.N*s.B z)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0)
      (c : ∀ i, (kit (a i)).Cfg (x i)) :
    let cost := ∑ i, (kit (a i)).cost (c i).rows
    costGate.Accept j cost →
      (∑ i, (c i).rows.card ≤ s.N*s.B z*s.B 1) ∧
      -(s.D:ℤ) ≤ costGate.exponent j cost ∧ costGate.exponent j cost ≤ 0
attribute [instance] Compression.finite

structure Compression.Sharp {s : Scale} {z t : ℕ} {A : Type} {b : A → ℕ} {S : ∀ a, Slab (b a)}
    (u : Compression s z t S) (c : ℕ) : Prop where
  fields : Nat.card u.D ≤ 1+4*s.T
  records : ∀ a, Nat.card (u.kit a).R ≤ 2^(s.B (t+22))
  keys : ∀ a, Nat.card (u.kit a).K ≤ 2^(s.B (t+22))
  levels : ∀ a r, (u.kit a).heat r ≤ c
  charge : ∀ a r d, |(u.kit a).charge r d| ≤ s.B c

variable {b K w Z n : ℕ} {D : Type} {U : Kit b D}

lemma Well.trim_counts (h : Well U K w Z n) {B : ℕ} (a : (K+1)*w+3 ≤ B) :
    Nat.card U.trim.R ≤ 2^B ∧ Nat.card U.trim.K ≤ 2^B := by
  refine ⟨h.card.trans (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  refine U.card_trim_key.trans ((Nat.mul_le_mul_right 8 h.card).trans ?_)
  rw [show 8 = 2^3 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) a

lemma Well.tiny_trim (h : Well U K w Z n) {B l : ℕ} (a : (K+1)*w+3 ≤ B) (c : Z ≤ 2^l) :
    Tiny U.trim B l :=
  ⟨(h.trim_counts a).1,inferInstance,(h.trim_counts a).2,
    fun r d => (h.charge r d).trans (by exact_mod_cast c)⟩

end SumProductProof.Grammar

end

