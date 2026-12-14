import IntegerBook

/- Extension to rationals by clearing denominators. The positive
common multiple is immaterial. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {X Y S : Type} [Finite X] [Finite Y] {B : Board S X}
    {x : X → ℚ} {u : X → ℤ} {m : ℕ}

def Clears (x : X → ℚ) (m : ℕ) (u : X → ℤ) :=
  0 < m ∧ ∀ i, (u i : ℚ) = (m:ℚ)*x i

lemma clearable (x : X → ℚ) : ∃ m : ℕ, ∃ u, Clears x m u := by
  let _ := Fintype.ofFinite X
  let m := ∏ i, (x i).den
  have hm : 0 < m := Finset.prod_pos (fun i _ => Rat.den_pos (x i))
  have h (i : X) : (x i).den ∣ m :=
    Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
  choose k hk using h
  refine ⟨m,fun i => (x i).num * (k i:ℤ),hm,fun i => ?_⟩
  rw [hk i]
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

def common (x : X → ℚ) := (clearable x).choose
def cleared (x : X → ℚ) := (clearable x).choose_spec.choose

lemma clears_spec (x : X → ℚ) : Clears x (common x) (cleared x) :=
  (clearable x).choose_spec.choose_spec

omit [Finite X] in
lemma Clears.unique {n : ℕ} {v : X → ℤ} (h : Clears x m u) (k : Clears x n v) :
    (n:ℤ) • u = (m:ℤ) • v := by
  funext i
  apply Int.cast_injective (α:=ℚ)
  simp only [Pi.smul_apply,smul_eq_mul,Int.cast_mul,h.2,k.2,Int.cast_natCast]
  ring

namespace Book
variable (H : Book S)

def qval (B : Board S X) (x : X → ℚ) : WithBot ℝ := H.val B (cleared x)
def qreal (B : Board S X) (x : X → ℚ) : ℝ := H.real B (cleared x)

lemma of_clear (B : Board S X) (h : Clears x m u) : H.qval B x = H.val B u := by
  have k := clears_spec x
  rw [qval,← H.scale B (cleared x) (show (m:ℤ) ≠ 0 by exact_mod_cast h.1.ne'),
    k.unique h,H.scale B u (show (common x:ℤ) ≠ 0 by exact_mod_cast k.1.ne')]

lemma qval_int (B : Board S X) (u : X → ℤ) :
    H.qval B (Int.cast ∘ u) = H.val B u :=
  H.of_clear (m:=1) B ⟨one_pos,fun i => by simp⟩


lemma qreal_int (B : Board S X) (u : X → ℤ) :
    H.qreal B (Int.cast ∘ u) = H.real B u := by
  change (H.qval B (Int.cast ∘ u)).unbotD 0 = _
  rw [H.qval_int]
  rfl

lemma qval_bot (B : Board S X) (x : X → ℚ) : H.qval B x = ⊥ ↔ x = 0 := by
  rw [qval,H.dead]
  constructor
  · intro e
    funext i
    have h := clears_spec x
    have he := h.2 i
    rw [e,Pi.zero_apply,Int.cast_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left ((Nat.cast_pos.mpr h.1 : (0:ℚ)<_).ne')
  rintro rfl
  funext i
  apply Int.cast_injective (α:=ℚ)
  rw [(clears_spec _).2]
  simp

@[simp] lemma qzero (B : Board S X) : H.qval B 0 = ⊥ := (H.qval_bot ..).mpr rfl

lemma qval_eq (B : Board S X) (hx : x ≠ 0) : H.qval B x = ↑(H.qreal B x) :=
  H.val_eq_real B ((H.dead B (cleared x)).not.mp ((H.qval_bot B x).not.mpr hx))

end Book


end
end Ledger
