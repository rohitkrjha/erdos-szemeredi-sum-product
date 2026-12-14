import RationalKernels
import WireAllowance

/- Compatibility of rational costs with tensor operations. No
valuations on number fields enter. -/
set_option autoImplicit false
set_option maxHeartbeats 835000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {X S Y : Type} {x : X → ℚ} {m : ℕ} {u : X → ℤ}

lemma Clears.power (h : Clears x m u) (n : ℕ) :
    Clears (tpow x n) (m^n) (tpow u n) := by
  refine ⟨pow_pos h.1 n,fun z => ?_⟩
  simp [Int.cast_prod,h.2, Finset.prod_mul_distrib]

lemma Clears.scalar (h : Clears x m u) (q : ℚ) :
    Clears (q • x) (m * q.den) (q.num • u) := by
  refine ⟨mul_pos h.1 q.den_pos,fun z => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,Int.cast_mul,h.2,Nat.cast_mul,← Rat.den_mul_eq_num]
  ring

namespace Book
variable (H : Book S) [Finite X] [Finite Y] {B : Board S X} {C : Board S Y} {y : Y → ℚ}

lemma qscale (B : Board S X) {q : ℚ} (hq : q ≠ 0) (x : X → ℚ) :
    H.qval B (q • x) = H.qval B x := by
  have hn : q.num ≠ 0 := by simpa using hq
  rw [H.of_clear _ ((clears_spec x).scalar q),H.scale _ _ hn]
  rfl

lemma qpow (B : Board S X) (x : X → ℚ) (n : ℕ) :
    H.qval (B.pow n) (tpow x n) = n • H.qval B x := by
  rw [H.of_clear _ ((clears_spec x).power n), H.power]
  rfl

lemma qpull {f : Y → X} (hf : C.Local B f) (he : ∀ i, y i = x (f i)) :
    H.qval C y ≤ H.qval B x := by
  rw [show y = fun i => x (f i) from funext he]
  exact H.qcontract (Board.res_pull x hf)

lemma qwire (s t : S) (J : Type) [Finite J] [Nonempty J] :
    H.qval (Board.wire s t J) (wire J ℚ) = ↑(H.cost s t J) := by
  have e : wire J ℚ = Int.cast ∘ wire J ℤ := by ext; simp [wire,apply_ite (Int.cast : ℤ → ℚ)]
  rw [e,H.qval_int]
  exact H.val_eq_real _ (wire_live J)

end Book


end
end Ledger
