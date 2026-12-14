import RationalValues

/- Clearing a rational restriction preserves its product form. The
integer books are invariant under nonzero scaling of the output. -/
set_option autoImplicit false
set_option maxHeartbeats 890000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y : Type} {B : Board S X} {C : Board S Y}
    {x : X → ℚ} {y : Y → ℚ} {u : X → ℤ} {v : Y → ℤ} {m n : ℕ}

lemma Clears.pure (h : Clears x m u) (hp : B.Pure x) : B.Pure u := by
  intro s a b
  apply Int.cast_injective (α:=ℚ)
  simp only [Int.cast_mul,h.2]
  rw [mul_mul_mul_comm (m:ℚ) (x a), hp s a b]
  ring

lemma Clears.pair (h : Clears x m u) (k : Clears y n v) :
    Clears (tmul x y) (m*n) (tmul u v) := by
  refine ⟨mul_pos h.1 k.1,fun z => ?_⟩
  simp only [tmul_apply,Int.cast_mul,h.2,k.2,Nat.cast_mul]
  ring

variable [Finite X] [Finite Y]

lemma Clears.transfer (h : Clears x m u) (k : Clears y n v) (e : B.Res x C y) :
    ∃ a : ℤ, a ≠ 0 ∧ ∃ b : ℤ, b ≠ 0 ∧ B.Res (a • u) C (b • v) := by
  let _ := Fintype.ofFinite X
  obtain ⟨f,hf,hx⟩ := (Board.res_iff ..).mp e
  obtain ⟨l,g,hg⟩ := clearable f
  have hm := h.1
  have hn := k.1
  have hl := hg.1
  refine ⟨n,by positivity,(m:ℤ)*l,by positivity, (Board.res_iff ..).mpr ⟨g,hg.pure hf,fun j => ?_⟩⟩
  apply Int.cast_injective (α:=ℚ)
  simp only [Pi.smul_apply,smul_eq_mul,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
    k.2,hx,h.2,hg.2,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma Book.qcontract (H : Book S) (e : B.Res x C y) : H.qval C y ≤ H.qval B x := by
  obtain ⟨a,ha,b,hb,f⟩ := (clears_spec x).transfer (clears_spec y) e
  have k := H.contract f
  rwa [H.scale _ _ ha,H.scale _ _ hb] at k

lemma Book.qpair (H : Book S) (B : Board S X) (C : Board S Y) (x : X → ℚ) (y : Y → ℚ) :
    H.qval (B.prod C) (tmul x y) = H.qval B x + H.qval C y := by
  rw [H.of_clear _ ((clears_spec x).pair (clears_spec y)),H.pair]
  rfl


end
end Ledger
