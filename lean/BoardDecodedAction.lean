import BoardPacketAction
import RestoreIdentity
import BoardProbeLists

/- Decode the shorter discrepancy sums. Every earlier difference
is killed and the distinguished letter gives an identity, leaving
the same discrepancy rectangle in both cases. -/
set_option autoImplicit false
set_option maxHeartbeats 1030000
namespace DecodedAction
noncomputable section
open Classical Ledger
open Real (log exp)

open PacketAction ProbeLists ListArrays GoodTerms DecodingMatrices
open scoped Kronecker
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ Z β Λ v)
variable {p : ℕ} [Fact p.Prime]
    (w : PacketWitness.Witness _ _ _ _ _ p d.S none d.R d.left d.right a k l r
      (DyadicPlan.unitSize r h) β)

abbrev Small := Fin n → w.B
abbrev Wide := Fin n → w.V
abbrev Decoder := Reader (Output d) (Small d w) d.W (Wide d w) d.U (ZMod p)

def first (x : Input d) := together fun j => w.F (x j)
def operation (Δ : Decoder d w) (Z : Cell d → ℤ) :=
  act (first d w) Δ (Int.cast ∘ Z)
def error (Δ : Decoder d w) (S : Tag N b → Matrix d.U d.W ℤ) :=
  PacketAction.residual (left d) (right d) Prod.fst (remainder w) (fun q => (S q).map Int.cast) Δ
def part (Δ : Decoder d w) (S : Tag N b → Matrix d.U d.W ℤ) :=
  PacketAction.residual (left d) (right d) Prod.fst (fun i u z => raw w i u z - remainder w i u z)
    (fun q => (S q).map Int.cast) Δ

lemma main (Δ : Decoder d w) (S : Tag N b → Matrix d.U d.W ℤ) :
    operation d w Δ (pile (left d) (right d) (labels d) S) - error d w Δ S =
      part d w Δ S := by
  rw [operation,cast_pile,part,← PacketAction.linear]
  exact congrArg (· - error d w Δ S)
    (PacketAction.eval (left d) (right d) Prod.fst (first d w) Δ
      (fun i => (matrix d i).map Int.cast) (fun q => (S q).map Int.cast))
lemma exact_parts (i : Fin N) (hb : 0 ≤ β) :
    ∃ Δ : Decoder d w,
      part d w Δ (prior d i.val) = 0 ∧
      part d w Δ (attach d i (d.S i none)) =
        tmul (Int.cast ∘ identity d i) (wire (Small d w) (ZMod p)) := by
  choose Δ hΔ using RestoreIdentity.restore w i hb
  refine ⟨Δ,?_,?_⟩
  · funext x
    simp only [part,PacketAction.residual,Pi.zero_apply]
    split
    · rename_i hx
      have he := (hΔ _ x.1.2.1.1 x.1.1.2.1 x.1.1.2.2.1 hx.2.symm).1 x.1.2.1.2
      rw [prior]
      split
      · have ha (A B : Matrix d.U d.W ℤ) :
            (A-B).map (Int.cast : ℤ → ZMod p) =
              castMat (ZMod p) A - castMat (ZMod p) B := by
          ext; simp [castMat]
        rw [ha,he]
        rfl
      simp
    rfl
  · apply funext
    rintro ⟨⟨⟨x,u,z,y⟩,q,a,b⟩,v,c⟩
    by_cases hq : q = (i,none)
    · subst q
      by_cases hy : y = right d z
      · subst y
        have he := (hΔ (right d z) i u z rfl).2 rfl
        unfold castMat at he
        have hz := congrArg (fun D => D (c,b) (v,a)) he
        simp only [Matrix.smul_apply,Matrix.one_apply,Prod.mk.injEq,smul_eq_mul] at hz
        simp [part,PacketAction.residual,identity,pile,tile,attach,labels,matrix,tmul_apply,
          Matrix.one_apply,wire,hz,eq_comm]
        split_ifs <;> simp_all [eq_comm]
      simp [part,PacketAction.residual,identity,pile,tile,tmul_apply,hy]
    simp [part,PacketAction.residual,attach,hq,identity,pile,tmul_apply]

theorem decoded (i : Fin N) (hb : 0 ≤ β) :
    ∃ Δ : Decoder d w,
      operation d w Δ (old d i.val) = error d w Δ (prior d i.val) ∧
      operation d w Δ (target d i) -
        tmul (Int.cast ∘ identity d i) (wire (Small d w) (ZMod p)) =
          error d w Δ (attach d i (d.S i none)) := by
  obtain ⟨Δ,ho,hi⟩ := exact_parts d w i hb
  refine ⟨Δ,sub_eq_zero.mp ((main d w Δ _).trans ho),?_⟩
  exact sub_eq_iff_eq_add.mpr (sub_eq_iff_eq_add'.mp ((main d w Δ _).trans hi))

end
end DecodedAction
