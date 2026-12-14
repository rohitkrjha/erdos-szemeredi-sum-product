import CrossingProof.PriorityCoding
import CrossingProof.ExactRefinement

/- Chapter 8. §8.4. Restrict the structural alphabet to the actual endpoints. No extra choice of labels remains over a presentation. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof.Kit

variable {b : ℕ} {D : Type} (U : Kit b D)

def trim : Kit b D where
  toKnit := { U.toKnit with
    K := Set.range (Socket.ends U.sock)
    sock := fun r i => (⟨_,(r,i,true),rfl⟩,⟨_,(r,i,false),rfl⟩)
    sound := by
      intro V _ ne G f h a
      let un (p : Socket (Set.range (Socket.ends U.sock))) : Socket U.K := (p.1.val,p.2.val)
      obtain ⟨inj,p⟩ := U.sound ne G f (fun d => congrArg un (h d)) a
      exact ⟨fun _ _ e => inj (congrArg un e),p⟩ }
  wt := U.wt
  cheap := U.cheap

instance : Finite U.trim.K := Set.finite_range (Socket.ends U.sock)
lemma card_trim_key : Nat.card U.trim.K ≤ Nat.card U.R * 8 := by
  have := Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f:=Socket.ends U.sock))
  change Nat.card (Set.range (Socket.ends U.sock)) ≤ _
  simpa [Nat.card_prod,Port] using this

lemma same_trim : SameMatches U.sock U.trim.sock := by
  intro r i s j
  simp [trim,Socket.ends,Prod.ext_iff,Subtype.ext_iff]

def untrim : U.trim.toKnit.Proj U.toKnit where
  forget := id
  terminal _ := rfl
  bit _ := rfl
  charge _ := rfl
  heat _ := rfl
  compatible := U.same_trim.mpr

def trimRefines : U.trim.Refines U where
  toProj := U.untrim
  wt _ := rfl
  bijective _ := U.untrim.bijective_cfg fun _ _ _ f _ hm =>
    ⟨f,⟨fun _ => rfl,(SameMatches.match_iff U.same_trim).mp hm⟩,fun _ p => funext p.1⟩

end SumProductProof.Kit

end

