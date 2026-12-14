import LocalRenaming
import MergingSites

/- Exact rational maps between integral tables. Requiring an integral kernel up to a single scalar is equivalent. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Pack
noncomputable section
open Classical
open Real (log exp)

variable {S R T : Type} {U V W Y : Pack S}

def rat (U : Pack S) : U.X → ℚ := Int.cast ∘ U.x

def Takes (U V : Pack S) := V.B.Res V.rat U.B U.rat

@[refl] lemma Takes.refl (U : Pack S) : U.Takes U := Board.res_refl .. 

lemma Takes.trans (h : U.Takes V) (k : V.Takes W) : U.Takes W :=
  Board.Res.trans k h

lemma Rename.take (h : U.Rename V) : U.Takes V := by
  obtain ⟨e,f,g⟩ := h
  have z : U.rat = fun x => V.rat (e x) := funext fun x => congrArg _ (g x)
  unfold Takes
  rw [z]
  exact Board.res_pull _ (fun s x y => (f s x y).mp)

lemma rat_pair (U V : Pack S) :
    (U.pair V).rat = tmul U.rat V.rat := by
  funext x
  exact Int.cast_mul (U.x x.1) (V.x x.2)

lemma Takes.prod (h : U.Takes V) (k : W.Takes Y) :
    (U.pair W).Takes (V.pair Y) := by
  unfold Takes
  rw [rat_pair,rat_pair]
  exact Board.Res.tmul h k

lemma Takes.forward (h : U.Takes V) (f : S → T) :
    (U.send f).Takes (V.send f) := Board.Res.forward h f

lemma Takes.reflect {f : S → T} (hf : Function.Injective f)
    (h : (U.send f).Takes (V.send f)) : U.Takes V :=
  Board.Res.reflect hf h

lemma Takes.atom (U : Pack S) : (idle S).Takes U := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp U.live
  have h : U.rat i ≠ 0 := Int.cast_ne_zero.mpr hi
  have p : (idle S).rat = fun _ => U.rat i * (U.rat i)⁻¹ := by
    funext j
    rw [mul_inv_cancel₀ h]
    exact Int.cast_one
  unfold Takes
  rw [p]
  exact Board.res_pull_mul (f:=fun _ => i) _ (fun s _ _ _ => U.B.refl s i)
    ((idle S).B.pure_const _)

lemma big_left (U V : Pack S) : U.Takes (U.pair V) :=
  U.pair_idle.symm.take.trans ((Takes.refl U).prod (Takes.atom V))

lemma big_right (U V : Pack S) : V.Takes (U.pair V) :=
  (big_left V U).trans (U.pair_swap V).symm.take


end
end Ledger.Pack
