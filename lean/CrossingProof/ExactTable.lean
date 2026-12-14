import CrossingProof.Straight
import CrossingProof.Window
import CrossingProof.TailDigits

/- Chapter 8. §8.2. The state bound in the clipping argument is independent of the chosen precision and of the intermediate integer weights. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

variable {K M L H w s : ℕ}
variable {N : ℕ} {P : Polygon N w s}

lemma Piece.bound_term {p : Piece s} (h : p.small (1000*w)) (hs : s ≤ 4*K) (x : Bdy w s) :
    Below (p.e + ((12000*K*w : ℕ) : ℤ)) (p.term x) := by
  apply (Below.pow p.e).mul
  apply Below.int
  apply (Map.abs_partition_le _ _ _ _ h).trans
  apply pow_le_pow_right₀ (by decide)
  rw [Nat.card_fin]
  calc
    _ ≤ 1000*w*(12*K) := Nat.mul_le_mul_left _ (p.size.trans (by omega))
    _ = _ := by ring

lemma Piece.central {p : Piece s} (h : p.small (1000*w))
    (m : -((L*w : ℕ):ℤ) ≤ p.e ∧ p.e ≤ ((H*w : ℕ):ℤ)) : p.Bounds K M L H w := by
  simp only [Nat.cast_mul] at m
  refine ⟨by rw [neg_mul];exact m.1,m.2.trans ?_,
    h.mono (Nat.mul_le_mul_right _ (by omega)),fun _ _ => h⟩
  gcongr
  omega

theorem Polygon.Approx.exact_table (a : P.Approx ((L+H)*w) w)
    (h : P.Small K) (hs : 0 < s) (hk : s ≤ 4*K)
    (hm : 12000*K*w+w+2 ≤ M*w) :
    ∃ (J : Type) (_ : Fintype J) (t : J → Piece s),
      Fintype.card J ≤ 2^w+2*(M*w+1) ∧ (∀ j, (t j).Bounds K M L H w) ∧
      ∀ x, (P.eval x : ℝ) = ∑ j, (t j).term x := by
  rw [add_mul] at a
  obtain ⟨I,_,p,hc,width,expansion⟩ := a
  let e (i : I) := (p i).e
  have orig (x) : |P.eval x| ≤ 2^(12000*K*w) :=
    (h.eval_bound x).trans (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right _ (by omega)))
  choose low high bl bh eq using fun x =>
    clip (l:=L*w) (h:=H*w) _ e (fun i => (p i).term x) (orig x)
      (fun i => ⟨_,rfl⟩) (fun i => Piece.bound_term (width i) hk x) hc hm (expansion x)
  obtain ⟨u,hu,eu⟩ := terminal_digits (L:=L) (H:=H) hs hk low bl _ (.inl rfl)
  obtain ⟨v,hv,ev⟩ := terminal_digits (L:=L) (H:=H) hs hk high bh _ (.inr rfl)
  let J := Window e (L*w) (H*w)
  refine ⟨_,inferInstance,Sum.elim (fun i : J => p i) (Sum.elim u v),?_,?_,?_⟩
  · rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,two_mul]
    exact Nat.add_le_add_right ((Fintype.card_subtype_le _).trans hc) _
  · rintro (i|i|i)
    · exact Piece.central (width i) i.property
    · exact hu i
    · exact hv i
  intro x
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,eq,eu,ev]
  rfl

end SumProductProof.Patch

end

