import DenseOffsets
import BoardRevealPosition

/- A direct extraction of two independent shared labels and
the ordered product. Use the progression-free label idea from
the switch estimate, with opposite offsets on two shorter wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1140000
namespace PositionBonus
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement ListArrays SelectedPosition WordDeletion RevealPosition DenseOffsets
variable {K X D Y Q W U B V : Type} {m : ℕ} {g t : ℝ}

def stripe (t : ℝ) : Fin 3 → Plane := ![A,M t,L t]

lemma cover (t : ℝ) : Finset.univ.image (stripe t) = tri t := by
  ext x
  simp [tri,stripe,Fin.exists_fin_succ,eq_comm]

def output (R : Index X D Y Q W U → ℚ) (I : Index X D Y Q W W → ℚ)
    (m : ℕ) : Ordered X D Y Q W U m → ℚ :=
  tmul (shared (Fin 4) (Fin (m+1)) ℚ) (tmul I (tpow R m))

variable (R : Index X D Y Q W U → ℚ) (I : Index X D Y Q W W → ℚ) (C : Code (m+1)) (r : U)

def inputs (p : Ordered X D Y Q W U m × (Fin 3 → C.J)) :=
  (order r p.1,(C.plus (p.1.1 0) (p.2 0),C.plus (p.1.1 1) (p.2 2)),
    (C.minus (p.1.1 2) (p.2 1),C.minus (p.1.1 1) (p.2 2)))

omit F in
lemma compute (p : Ordered X D Y Q W U m × (Fin 3 → C.J)) :
    tmul (output R I m) (shared (Fin 3) C.J ℚ) p =
      tmul (ideal R I m) (tmul (wire (Fin (2*(m+1))) ℚ) (wire (Fin (2*(m+1))) ℚ))
        (inputs C r p) := by
  by_cases h : p.1.1 0 = p.1.1 3 ∧ p.1.1 2 = p.1.1 0
  · have same : (∀ i j, p.1.1 i = p.1.1 j) ↔ p.1.1 0 = p.1.1 1 := by
      refine ⟨fun he => he 0 1,fun he => ?_⟩
      have h' (i : Fin 4) : p.1.1 i = p.1.1 0 := by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
        exacts [rfl,he.symm,h.2,h.1.symm]
      exact fun i j => (h' i).trans (h' j).symm
    simp only [tmul_apply,output,inputs,shared,wire,h.2,ite_mul,one_mul,zero_mul,
      mul_ite,mul_zero,mul_one,← ite_and]
    simp only [and_comm.trans (C.read (p.1.1 0) (p.1.1 1) p.2)]
    by_cases ha : p.1.1 0 = p.1.1 1
    · rw [result R I r p.1 (same.mpr ha)]
      simp [same,ha]
    simp [same,ha]
  have bad : ¬(∀ i j, p.1.1 i = p.1.1 j) := fun hb => h ⟨hb 0 3,hb 2 0⟩
  simp [inputs,output,shared,ideal,RevealPosition.order,h,bad]
variable [Finite X] [Finite D] [Finite Y] [Finite Q] [Finite U] [Finite W]

lemma price_shared {J X : Type} [Fintype J] [Nonempty J] [Finite X] [Nonempty X]
    (u : J → Plane) :
    charges.qval (Board.shared u X) (shared J X ℚ) =
      ↑(width (Finset.univ.image u) * log (Nat.card X)) := by
  have he : shared J X ℚ = Int.cast ∘ shared J X ℤ := by
    funext x
    simp [shared]
  rw [he,charges.qval_int,ready.equal]

include r in
lemma bonus :
    ↑(width (sites g t)*log (↑m+1)) +
      (charges.qval (layout g t X D Y Q W W) I + m • charges.qval (layout g t X D Y Q W U) R) +
      ↑(width (tri t)*log C.J.card) ≤
    charges.qval (record g t X D Y Q W U m) (ideal R I m) +
      ↑(fee t * (log 2 + log (↑m+1))) := by
  let V := Fin (2*(m+1))
  have h : ((stage g t X D Y Q W U m).prod (Board.shared (stripe t) C.J)).Local
      ((record g t X D Y Q W U m).prod
         ((Board.wire A (L t) V).prod (Board.wire (M t) (L t) V))) (inputs C r) := by
    intro s x y e
    refine ⟨positions s e.1 r,⟨?_,?_⟩,?_,?_⟩
    · rintro rfl
      exact congrArg₂ C.plus (e.1.1 0 rfl) (e.2 0 rfl)
    · rintro rfl
      exact congrArg₂ C.plus (e.1.1 1 rfl) (e.2 2 rfl)
    · rintro rfl
      exact congrArg₂ C.minus (e.1.1 2 rfl) (e.2 1 rfl)
    · rintro rfl
      exact congrArg₂ C.minus (e.1.1 1 rfl) (e.2 2 rfl)
  have hu := charges.qpull h (compute R I C r)
  unfold stage output at hu
  simp only [V,charges.qpair,price_shared,charges.qwire,charges.qpow,covered,cover,
    ready.geom.segment,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_fin,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (m:ℝ)+1 ≠ 0)] at hu
  rw [fee,add_mul,WithBot.coe_add]
  exact hu

end
end PositionBonus
