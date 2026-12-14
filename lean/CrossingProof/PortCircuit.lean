import CrossingProof.RecordCircuit
import CrossingProof.IndexedOutputs

/- Chapter 8. §8.7. For each port the forward and reversed pair are sent with opposite signs. The key is copied and the two internal endpoints come from short lookups. -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns
variable [s.Ample]

def colors (a : S.Cell) (i : Port) : Socket S.Dye :=
  (⟨a.1,((S.u.kit a.1).sock a.2 i).1⟩,⟨a.1,((S.u.kit a.1).sock a.2 i).2⟩)

lemma color_easy (i : Port) :
    S.sockCode.Easy (fan s) S.tileCode.src (fee s 0) (fun r => S.ports r i) := by
  have a := Easy.id (w:=fan s) (k:=0) S.tileCode
  have h := direct_read (c:=(tiny S.Dye).prod (tiny S.Dye)) a.snd S.cell_short
    (fun r => S.colors r i)
  have k := a.fst.mono (show 0 ≤ 1 by decide)
  exact ((k.prod h.fst).prod (k.prod h.snd)).mono (s.B_pos _)

lemma colors_emit : Emit s S.tileCode S.sockCode 0 (First.portCharge S.ports) := by
  refine Emit.array (I:=Port × Bool) ?_
    (fun i r => if i.2 then S.ports r i.1 else (S.ports r i.1).swap)
    (fun i _ => polarity i.2 false) ?_ (fun _ => .const _) ?_ ?_
  · rw [Nat.card_prod,Port,Nat.card_fin,show Nat.card Bool = 2 by simp]
    polycost s
  · rintro ⟨i,b⟩
    have u := S.color_easy i
    cases b
    · exact u.snd.prod u.fst
    exact u
  · rintro ⟨i,b⟩ r
    cases b <;> exact amplitude_pos s
  intro r
  rw [Fintype.sum_prod_type]
  simp [First.portCharge,First.pairCharge,polarity]

lemma color_run : Emit s S.rowCode S.sockCode 4 S.colorCols.row :=
  (Emit.zero.choice Emit.zero).choice S.colors_emit

end SumProductProof.Second.Stage

end

