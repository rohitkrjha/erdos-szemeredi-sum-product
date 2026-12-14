import ProbeSamples

/- The normalization at every target supplies a left inverse for every
probe over the certificate field, so no rank hypothesis is required. -/
set_option autoImplicit false
set_option maxHeartbeats 610000
namespace ProbeRank
noncomputable section
open Classical Finset ProbeSamples TaylorProbes WittEvaluation
open IntegralExpressions JetBounds PivotEnergy

variable {I R D L β α K : Type} [Fintype R] [Fintype D] [Field K]
variable {s J A C p n : ℕ} [Fact p.Prime] {ζ : ℝ} {H : I → ℝ}
variable {x : I → α → ℤ}

omit [Fintype D] in
lemma left_inverse {M : I → L → Matrix R D ℤ} [DecidableEq D]
    (h : Certified x M s J C p K) (i : I) (l : L) :
    ∃ G : Matrix D R K, G * (M i l).map (fun z => (z:K)) = 1 := by
  choose w hw hg he using h i
  let E := run (RingHom.id K) (pointZ p s K (x i))
  refine ⟨Matrix.of fun r a => E (w r a),?_⟩
  ext r q
  have hq := High.vanish (he r l q) (by positivity)
  rw [map_sub,sub_eq_zero] at hq
  rw [Matrix.mul_apply,Matrix.one_apply]
  simpa only [response,map_sum,map_mul,map_intCast,apply_ite E,map_one,map_zero,Matrix.map_apply,
    Matrix.of_apply,E] using hq

lemma dimensions {M : I → L → Matrix R D ℤ} (h : Certified x M s J C p K)
    (i : I) (l : L) : Fintype.card D ≤ Fintype.card R := by
  obtain ⟨G,hG⟩ := left_inverse h i l
  have e := Matrix.rank_mul_le_right G ((M i l).map (fun z => (z:K)))
  rw [hG,Matrix.rank_one] at e
  exact e.trans (Matrix.rank_le_card_height _)

variable [Fintype β] [Fintype α] {M : I → Option β → Matrix R D ℤ}
lemma size (h : Test x H M s C J A ζ) (i : I) : Fintype.card D ≤ Fintype.card R := by
  obtain ⟨p,_,hp,K,hK,_,_,he⟩ := h.certificates 0
  exact dimensions he i none

lemma more (h : Test x H M s C J A ζ) (i : I) (hH : 0 < H i) (hz : 0 < ζ) (hJ : 0 < J) :
    Nonempty β := by
  by_contra! he
  obtain ⟨e,g,_,_,hs⟩ := h.factors i
  have h0 : univ.lcm g = 1 := by simp
  rw [h0,Nat.cast_one,Real.log_one,mul_zero] at hs
  exact (not_le.mpr (by positivity)) hs

end
end ProbeRank
