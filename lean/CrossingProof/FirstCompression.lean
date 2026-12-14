import CrossingProof.PaddedCircuit
import CrossingProof.BriefRows
import CrossingProof.SparseGuarantee
import CrossingProof.BoundedGraph

/- Chapter 8. §8.6. First compression. One description works for all inputs. Its extra size certificate records the sharper limits used by the second compression. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Classical
namespace SumProductProof

open Filter First

theorem first_compression (cross : CrossingRule) :
    ∀ᶠ s in Scale.large, ∀ F : Host s, F.Fast →
      ∃ S : Soup s, S.SmallA ∧ S.Bounded ∧ (∃ b : S.Brief, b.Budget) ∧
        ∀ x, Near (1/4) (F.val x) (S.val x) := by
  obtain ⟨_,works⟩ := sharp_compression (patch_of_crossing cross) p₁ z₁ 100
  filter_upwards [Scale.ample_often,works] with s ample run
  intro F hs
  obtain ⟨A,tiny,agree⟩ := panel_of_host hs
  obtain ⟨u,_⟩ := run (fun _ : Unit => A) (fun _ => port_pos s) (fun _ => tiny)
  let P := (library u).tag (narrow u)
  let b := (library u).brief (narrow u)
  exact ⟨P.soup,small_rows P (narrow u).dim,b.bounded,⟨b,b.budget⟩,approx u P agree⟩

end SumProductProof

end

