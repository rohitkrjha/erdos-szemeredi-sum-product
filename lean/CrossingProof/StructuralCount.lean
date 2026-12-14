import CrossingProof.EncodingLists
import CrossingProof.PartitionLayer
import CrossingProof.Volume

/- Chapter 8. §8.4. A tuple of accepted structural configurations costs at most two widths per unit of volume, including a delimiter per panel. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Grammar

variable {I D : Type} [Fintype I] {b : I → ℕ} {x : ∀ i, Fin (b i) → Bool}
variable {G : CostGate D} {j : ℤ} {q N : ℕ} {P : ℤ → Prop}

lemma Ready.count {rate K w Z n : ℕ} {L : ∀ i, CutDeck (b i) D rate K}
    (h : ∀ i, Ready (L i) w Z n) (hq : 0 < q) (hK : 0 < K) (hw : 0 < w)
    (hN : ∑ i, b i ≤ N) (A : Finset (∀ i, (L i).Cfg (x i)))
    (hA : ∀ c ∈ A, volume q c ≤ N) : A.card ≤ 2^(2*w*N) := by
  have lim (i) : Nat.card (L i).R ≤ 2^w - 2 :=
    Nat.le_sub_of_add_le ((Nat.le_self_pow hK.ne' _).trans (h i).vocabulary)
  let f (c : A) (i) := (c.val i).rows
  have inj : Function.Injective f :=
    fun _ _ e => Subtype.ext (funext fun i => Knit.Cfg.ext (congrFun e i))
  have bound := card_soups lim inj (n:=N)
    (fun c => (size_le_volume hq c.val).trans (hA _ c.property))
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,Nat.sub_add_cancel (Nat.le_self_pow hw.ne' _),
    ← pow_mul] at bound
  have ni := (card_le_terms fun i => (L i).pos).trans hN
  apply bound.trans
  rw [mul_comm 2 w,mul_assoc,two_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.add_le_add_left ni _))

end SumProductProof.Grammar

end

