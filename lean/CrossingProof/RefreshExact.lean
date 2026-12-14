import CrossingProof.ProfileLift
import CrossingProof.Repartition

/- Chapter 8. §8.4. Lifting a genuine assembly through the reset is a bijection including the old state inside every new record. -/
set_option autoImplicit false
set_option maxHeartbeats 1360000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Reset

open Function
variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}
variable [NeZero b] {U : Kit b D} (p : Reset U rate K w Z n)

variable [Finite D]

def refines : p.deck.full.Refines U where
  toProj := p.proj
  wt _ := rfl
  bijective x := by
    apply p.proj.bijective_cfg
    intro V _ G f v m
    have e : (Multiset.tab f).card ≤ n := p.well.size ⟨_,v⟩
    rw [Multiset.card_tab] at e
    obtain ⟨l,⟨a,h⟩,un⟩ := p.unique_lift (p.profile ∘ f) (v.sound rfl m).2 e
    let lift (u : V) : p.deck.full.R := ⟨l u,f u,a u⟩
    have mat : G.Match (onPorts p.deck.full.sock lift) :=
      p.deck.toDeck.match_full.mpr ⟨h,(SameMatches.match_iff p.same).mp m⟩
    refine ⟨lift,⟨fun _ => rfl,mat⟩,?_⟩
    rintro g ⟨r,b⟩
    have hl : (fun u => (g u).1) = l := by
      refine un _ ⟨?_,(p.deck.toDeck.match_full.mp b).1⟩
      intro u
      exact (congrArg p.profile (r u).symm).trans (g u).2.2
    exact funext fun u => p.full_ext (congrFun hl u) (r u)

end SumProductProof.Grammar.Reset

end

