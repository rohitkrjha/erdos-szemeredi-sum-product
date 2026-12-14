import CrossingProof.HostLimits

/- Chapter 8. §8.7. Second compression. The first stage retains an explicit format for key and field validation. A single panel family replaces it uniformly on all inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Classical
namespace SumProductProof

open First Second Filter

theorem first_formatted (cross : CrossingRule) :
    ∀ᶠ s in Scale.large, ∀ F : Host s, F.Fast →
      ∃ B : Book s, ∀ x, Near (1/4) (F.val x) (B.A.val x) := by
  obtain ⟨_,works⟩ := sharp_compression (patch_of_crossing cross) p₁ z₁ 100
  filter_upwards [Scale.ample_often,works] with s ample run
  intro F hs
  obtain ⟨A,tiny,agree⟩ := panel_of_host hs
  obtain ⟨u,_⟩ := run (fun _ : Unit => A) (fun _ => port_pos s) (fun _ => tiny)
  exact ⟨fromLibrary (library u) (narrow u),approx u ((library u).tag (narrow u)) agree⟩

theorem second_compression (cross : CrossingRule) :
    ∀ᶠ s in Scale.large, ∀ B : Book s, ∃ A : Soup s, A.SmallB ∧ A.Bounded ∧
      ∀ x, Near (1/4) (B.A.val x) (A.val x) := by
  filter_upwards [Scale.ample_often,stages cross] with s ample library
  intro B
  obtain ⟨S⟩ := library B
  exact ⟨S.output,S.small,S.bounded,S.near⟩

end SumProductProof

end

