import CrossingProof.IntegerCompression
import CrossingProof.RecordWidth
import CrossingProof.AcceptedCodes
import CrossingProof.RealWidth

/- Chapter 8. §8.4. Version in the manuscript parameters. The test dimension is at most log₂ ℓ, contribution bound ℓ^c and all fields, with their identifiers, fit into the asserted number of bits. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Grammar

open Scale Filter

structure Compressed (l N z c : ℕ) (α : ℝ) {A : Type} {b : A → ℕ} (S : ∀ a, Slab (b a)) where
  D : Type
  [finite : Finite D]
  fields : Nat.card D ≤ Nat.log 2 l
  gate : CostGate D
  slope : ∀ d, |gate.slope d| ≤ 1
  limit : ∀ d, |gate.limit d| ≤ (N:ℤ)^2
  kit : ∀ a, Kit (b a) D
  charge : ∀ a r d, |(kit a).charge r d| ≤ (l:ℤ)^c
  data : ∃ Z u w : ℕ, (w:ℝ) ≤ (l:ℝ)^(α+1/100) ∧
    ∀ a, Nonempty (Encoded (kit a) c Z u w)
  near {I : Type} [Fintype I] (a : I → A) (h : ∑ i, b (a i) ≤ N*l^z)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
    Near (err (N*l^z)) ((2:ℝ)^j * ((∏ i, (S (a i)).value (x i) : ℤ) : ℝ))
      (bundleValue (fun i => kit (a i)) gate x j)
  bounds {I : Type} [Fintype I] (a : I → A) (h : ∑ i, b (a i) ≤ N*l^z)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0)
      (v : ∀ i, (kit (a i)).Cfg (x i)) :
    gate.Accept j (bill v) →
      (∑ i, (v i).rows.card ≤ N*l^z*l) ∧
      -((N:ℤ)^2) ≤ gate.exponent j (bill v) ∧ gate.exponent j (bill v) ≤ 0
attribute [instance] Compressed.finite

lemma real_parameters {s : Scale} {c z : ℕ} {α : ℝ} (a : 1/100 ≤ α)
    {A : Type} {b : A → ℕ} {S : ∀ a, Slab (b a)}
    {g : Compression s (10000*z) (roundIndex α) S} (h : g.Sharp c)
    (room : ∀ i, Nat.card (Block (b i) g.D c (s.B c) (s.B (roundIndex α+22))) ≤
        2^(s.B (roundIndex α+30))) :
    Nonempty (Compressed s.L s.N z c α S) := by
  refine ⟨{
    D := g.D
    fields := h.fields.trans s.fields_le
    gate := g.costGate
    slope := g.slope
    limit := fun d => by simpa [Scale.D] using g.limit d
    kit := g.kit
    charge := fun i r d => (h.charge i r d).trans (by exact_mod_cast s.fixed_poly c)
    data := ⟨_,_,_,s.power_output a,fun i => encode_sharp h i (room i)⟩
    near := ?_
    bounds := ?_ }⟩
  · intro I _ f u x j hj
    rw [s.L_pow] at u ⊢
    exact (g.near f u x j hj).relax (Nat.le_mul_of_pos_right _ (s.B_pos _))
  intro I _ f u x j hj v accepted
  rw [s.L_pow] at u ⊢
  obtain ⟨size,lo,hi⟩ := g.bounds f u x j hj v accepted
  exact ⟨size.trans (Nat.mul_le_mul_left _ (s.B_mono (by decide))),by simpa [Scale.D,bill] using lo,hi⟩

end SumProductProof.Grammar

end

