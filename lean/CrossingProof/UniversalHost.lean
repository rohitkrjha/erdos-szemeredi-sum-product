import CrossingProof.ProcessorTable
import CrossingProof.CableGluing
import CrossingProof.PinnedRows

/- Chapter 8. §8.5. Universal host lemma. Every supported cable assignment has one of two disjoint forms, and the same memory drives every seat and the real input contribution. The processor circuit is fixed before the specification. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

namespace Host
variable {s : Scale} [s.Ample]

lemma verifier_count (x : s.Input) (i : s.Pin) :
    (verifier s).pinCounts x i = (if i.val = 0 then 1 else 0) + score x i := by
  let g (c : s.Wiring) : ℤ := ∏ p, table (header x i p,c.val p)
  change (∑ᶠ c, g c) = _
  have ord (z : States s) : g (wiringCases (some z)) = stateTerm x i z :=
    Finset.prod_congr rfl fun _ _ => table_pack ..
  have quiet : g (wiringCases none) = if i.val = 0 then 1 else 0 := by
    trans ∏ _ : s.pid, (if i.val = 0 then (1:ℤ) else 0)
    · exact Finset.prod_congr rfl fun p _ => table_quiet (header x i p)
    split <;> simp
  trans ∑ᶠ a, g (wiringCases a)
  · refine sum_on_support wiringCases wiringCases_injective (fun _ => rfl) ?_
    intro c e
    have loc (p) := support (header x i p) (c.val p)
      (Finset.prod_ne_zero_iff.mp e p (Finset.mem_univ p))
    rcases wire_cases c loc with rfl|⟨z,rfl⟩
    · exact ⟨none,rfl⟩
    · exact ⟨some z,rfl⟩
  rw [finsum_option (Set.toFinite _),quiet]
  simp only [ord,state_count]

theorem diagonal {A : Soup s} (a : A.SmallB) (b : A.Bounded) :
    ∃ x, (verifier s).val x = 1 + A.val x := by
  obtain ⟨data⟩ := b
  let model : Sim A := ⟨data,a⟩
  obtain ⟨J⟩ := model.exists_session
  refine ⟨J.input,val_eq_one_add _ _ _ (fun i => ?_)⟩
  rw [verifier_count,J.score_pinCounts]
end Host

theorem universal_host : HostDiagonal := by
  filter_upwards [Scale.ample_often] with s g
  let _ : s.Ample := g
  exact ⟨Host.verifier s, Host.verifier_fast s,fun _ => Host.diagonal⟩

end SumProductProof

end

