import ChoiceOfKernel

/- A common index pays for a sum of restrictions supported on its sites. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Board
noncomputable section
open Classical
open Real (log exp)

variable {S R X Y J L I K : Type} {B : Board S X} {C : Board S Y}
    {u : J → S}

variable [Finite J] [Nonempty J] [Fintype L] [Field K]

lemma Res.labels [Finite X] (ha : B.supp ⊆ Set.range u) (hb : C.supp ⊆ Set.range u)
    {f : X → K} {g : L → Y → K} (hg : ∀ i, B.Res f C (g i)) :
    (B.prod (shared u L)).Res (Ledger.tmul f (Ledger.shared J L K)) C (∑ i, g i) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite J
  choose m hm he using fun i => (res_iff ..).mp (hg i)
  obtain ⟨F,hF,hv⟩ := interpolate ((B.supp_prod C).trans (Set.union_subset ha hb)) hm
  rw [res_iff]
  refine ⟨fun w => F ((w.1.1,w.2),w.1.2),?_,fun y => ?_⟩
  · exact hF.pull (C:=(B.prod (shared u L)).prod C) (u:=fun w => ((w.1.1,w.2),w.1.2))
      (fun _ _ _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩)
  simp only [Fintype.sum_prod_type,tmul_apply,mul_assoc,← Finset.mul_sum,
    shared_sum,hv,Finset.sum_apply,he]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

lemma Res.pure_label {g : L → X → K} (ha : B.supp ⊆ Set.range u)
    (h : ∀ i, B.Pure (g i)) : (shared u L).Res (Ledger.shared J L K) B (∑ i, g i) := by
  let := Fintype.ofFinite J
  obtain ⟨F,hF,hv⟩ := interpolate ha h
  rw [res_iff]
  refine ⟨fun w => F w.swap,hF.pull (u:=Prod.swap) (fun _ _ _ h => ⟨h.2,h.1⟩),fun y => ?_⟩
  simp only [Finset.sum_apply,shared_sum,Prod.swap_prod_mk,hv]

end
end Ledger.Board
