import GoodTerms

/- The part omitted in the two rank bounds decodes exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 940000
namespace RestoreIdentity
noncomputable section
open Classical Finset PacketCosts DecodingMatrices GoodTerms
open scoped Kronecker

lemma sum_tensor {K I U V X Y : Type} [Field K] [Fintype I]
    (T : Matrix X Y K) (A : I → Matrix V U K) :
    (∑ i, A i) ⊗ₖ T = ∑ i, A i ⊗ₖ T := by
  ext ⟨u,x⟩ ⟨v,y⟩
  simp only [Matrix.kronecker_apply,Matrix.sum_apply,sum_mul]

lemma sub_tensor {K U V X Y : Type} [Field K]
    (T : Matrix X Y K) (A B : Matrix V U K) :
    (A-B) ⊗ₖ T = A ⊗ₖ T - B ⊗ₖ T := by
  ext ⟨u,x⟩ ⟨v,y⟩
  simp only [Matrix.kronecker_apply,Matrix.sub_apply,sub_mul]

variable {I J D U W X Y L : Type} [Fintype J] [DecidableEq J]
    [Fintype D] [Fintype U] [DecidableEq W] {p r v k l a : ℕ}
    [Fact p.Prime] {β : ℝ}
    {S : I → L → Matrix U W ℤ} {q : L} {A : I → J → Matrix D D ℤ}
    {x : D → X} {y : D → Y}
    (w : PacketWitness.Witness I J L X Y p S q A x y a k l r v β)

lemma projected (i : I) (u z : J → D) (s : Finset J) :
    together (fun j => w.π * GoodTerms.slice w i u z s j) =
      if s = ∅ then (1 : Matrix (J → w.B) (J → w.B) (ZMod p)) else 0 := by
  by_cases hs : s = ∅
  · rw [ite_eq_left hs,hs]
    ext a b
    simp only [together,Matrix.of_apply,GoodTerms.slice,notMem_empty,ite_false,w.post,
      Matrix.one_apply,prod_boole,mem_univ,true_implies]
    simp only [funext_iff]
  rw [ite_eq_right hs]
  ext a b
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hs
  refine prod_eq_zero (mem_univ j) ?_
  simp [GoodTerms.slice,hj,Matrix.mul_sub,w.pre,w.post]

theorem restore (t : I) (hβ : 0 ≤ β) (m : J → Y) :
    ∃ D₀ : Matrix ((J → w.B) × W) ((J → w.V) × U) (ZMod p),
    ∀ (i : I) (u z : J → D), y ∘ z = m →
      (∀ g : L, D₀ * ((raw w i u z - remainder w i u z) ⊗ₖ
        (castMat (ZMod p) (S i q) - castMat (ZMod p) (S i g))) = 0) ∧
      (i = t → D₀ * ((raw w i u z - remainder w i u z) ⊗ₖ castMat (ZMod p) (S i q)) =
        (scalar A i u z : ZMod p) • 1) := by
  have e := Subsingleton.elim (inferInstance : DecidableEq J) (Classical.typeDecidableEq J)
  cases e
  obtain ⟨D₀,h⟩ := w.reads t m
  dsimp only at h
  refine ⟨D₀,fun i u z hm => ?_⟩
  have hk := fun s (hs : ((s : Finset J).card:ℝ) ≤ β * Fintype.card J) =>
    h i (GoodTerms.slice w i u z s) s hs (fun j hj => by simp [GoodTerms.slice,hj,← hm])
  rw [kept]
  constructor
  · intro g
    rw [sum_tensor,Matrix.mul_sum]
    refine sum_eq_zero fun s _ => ?_
    split
    · rename_i hs
      rw [block,Matrix.smul_kronecker,Matrix.mul_smul,(hk s hs).1 g,smul_zero]
    rw [Matrix.zero_kronecker,Matrix.mul_zero]
  · intro hi
    rw [sum_tensor,Matrix.mul_sum,sum_eq_single_of_mem ∅ (mem_univ _)]
    · have hs : ((∅:Finset J).card:ℝ) ≤ β*Fintype.card J := by
        simp only [card_empty,Nat.cast_zero]; positivity
      rw [ite_eq_left hs,block,Matrix.smul_kronecker,Matrix.mul_smul,
        (hk ∅ hs).2 hi,projected,ite_eq_left rfl,Matrix.one_kronecker_one]
    intro s _ hne
    split
    · rename_i hs
      rw [block,Matrix.smul_kronecker,Matrix.mul_smul,(hk s hs).2 hi,
        projected,ite_eq_right hne,Matrix.zero_kronecker,smul_zero]
    rw [Matrix.zero_kronecker,Matrix.mul_zero]

end
end RestoreIdentity
