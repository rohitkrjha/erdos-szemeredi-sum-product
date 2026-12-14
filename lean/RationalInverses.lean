import Mathlib

/- Extract a rational left inverse from a single residue packet.
Only the designated column block needs to be invertible. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
namespace RationalInverses
noncomputable section
open Classical Finset
open scoped Kronecker
variable {B V U W : Type} [Fintype U] [Fintype V] [Fintype W]
  [DecidableEq W] {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Fintype W] in
lemma column (P : Matrix V B K) (T : Matrix U W K) (D : Matrix (B × W) (V × U) K)
    (b : B) (Q : Matrix B B K) (h : D * (P ⊗ₖ T) = Q ⊗ₖ (1 : Matrix W W K))
    (hb : Q b b = 1) : ∃ L : Matrix W U K, L * T = 1 := by
  refine ⟨Matrix.of fun x u => ∑ v, D (b,x) (v,u) * P v b,?_⟩
  ext x y
  have he := congrArg (fun A => A (b,x) (b,y)) h
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,hb,one_mul] at he
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply,sum_mul,mul_assoc]
  exact (sum_comm).trans he

lemma invert {T : Matrix W W ℤ} (ht : T.det ≠ 0) :
    ∃ L : Matrix W W ℚ, L * T.map (Int.cast : ℤ → ℚ) = 1 := by
  let R := (Int.castRingHom ℚ).mapMatrix T
  have he : R.det ≠ 0 := by
    unfold R
    rw [← RingHom.map_det]
    simpa using ht
  exact ⟨R⁻¹,R.nonsing_inv_mul (isUnit_iff_ne_zero.mpr he)⟩

lemma transfer (T : Matrix U W ℤ) {D : Matrix W U (ZMod p)}
    (h : D * T.map (Int.cast : ℤ → ZMod p) = 1) :
    ∃ L : Matrix W U ℚ, L * T.map (Int.cast : ℤ → ℚ) = 1 := by
  let Q := D.map (fun z => (z.val:ℤ))
  have hq : Q.map (Int.castRingHom (ZMod p)) = D := by ext;simp [Q]
  have hp : (Int.castRingHom (ZMod p)).mapMatrix (Q*T) = 1 := by
    change (Q*T).map (Int.castRingHom (ZMod p)) = _
    rw [Matrix.map_mul,hq]
    exact h
  have hn : (Q*T).det ≠ 0 := by
    intro hn
    have he := (Int.castRingHom (ZMod p)).map_det (Q*T)
    rw [hn,map_zero,hp,Matrix.det_one] at he
    exact zero_ne_one he
  obtain ⟨V,hv⟩ := invert hn
  change V * (Q*T).map (Int.castRingHom ℚ) = 1 at hv
  rw [Matrix.map_mul,← Matrix.mul_assoc] at hv
  exact ⟨_,hv⟩

omit [Fintype W] in
lemma separate (T T' : Matrix U W ℤ) {D : Matrix W U ℚ} (h : D * T.map (Int.cast : ℤ → ℚ) = 1)
    (hd : ∀ u i j, T u i * T' u j = 0) :
    ∃ L : Matrix W U ℚ, L * (T - T').map (Int.cast : ℤ → ℚ) = 1 := by
  let L : Matrix W U ℚ := Matrix.of fun i u => if ∃ j, T u j ≠ 0 then D i u else 0
  refine ⟨L,Eq.trans ?_ h⟩
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : ∃ k, T u k ≠ 0
  · obtain ⟨k,hk⟩ := hu
    have hz := (mul_eq_zero.mp (hd u k j)).resolve_left hk
    simp [L,show ∃ l, T u l ≠ 0 from ⟨k,hk⟩,hz]
  · have hz : T u j = 0 := not_ne_iff.mp fun hn => hu ⟨j,hn⟩
    simp [L,hu,hz]

end
end RationalInverses
