import CrossingProof.LibraryBudget

/- Chapter 8. §8.7. All packet counts are compressed by one family with common costs and a common exponent coordinate. Summing the individual errors over profiles gives accuracy one quarter. -/
set_option autoImplicit false
set_option maxHeartbeats 1770000
noncomputable section
open Classical
namespace SumProductProof.Second

open Soup Codec
variable {s : Scale}

open Book Filter Grammar
structure Stage (B : Book s) where
  P : B.Panels
  correct : B.correct P
  u : Compression s degree 500 P

lemma stages (cross : CrossingRule) :
    ∀ᶠ s in Scale.large, ∀ B : Book s, Nonempty (Stage B) := by
  obtain ⟨_,f⟩ := sharp_compression (patch_of_crossing cross) sizeBound degree 500
  filter_upwards [Scale.ample_often,f] with s ample h
  intro B
  obtain ⟨P,sm,t⟩ := B.panels
  obtain ⟨u,_⟩ := h P B.term_pos sm
  exact ⟨P,t,u⟩

namespace Stage
variable {B : Book s} (S : Stage B)
def bundle (p : B.Profile) :=
  bundleValue (fun i => S.u.kit (p.len i)) S.u.costGate p.bits p.shift

def result (x : s.Input) : ℝ := ∑ᶠ p : B.Selected x, S.bundle p.val

variable [s.Ample]
lemma approximate (x : s.Input) : Near (1/4) (B.A.val x) (S.result x) := by
  let := Fintype.ofFinite (B.Selected x)
  rw [B.profile_identity S.correct,Book.total,result,finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype,show (1/4 : ℝ) = err 2 by norm_num [err]]
  exact Near.sum_budget (fun p _ => S.u.near p.val.len (B.ports p) p.val.bits
    p.val.shift p.property.hi) (by
      rw [Finset.card_univ,← Nat.card_eq_fintype_card]
      exact B.profile_count x) (error_room s)

end Stage

end SumProductProof.Second

end

