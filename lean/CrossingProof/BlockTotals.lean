import CrossingProof.InsideBlock

/- Chapter 8. §8.3. Assemble the unique sum certificates over all fibers, interpreting the empty fibers as having empty assignments. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator.Block

open Function Finset
variable {M B : ℕ} {V A : Type} {G : Map V} {n p : V → Fin M}

variable (S : SumScheme M B) [Fintype V]

lemma chk (hn : Injective n) (hp : Led G n p) (w : V → ℕ) (hw : ∀ v, w v ≤ B) :
    ∃! a, Checks S G n p w a := by
  have sol (i) : ∃! b, Within S G n p w i b := by
    cases isEmpty_or_nonempty {v // p v = i} with
    | inl h => exact ⟨isEmptyElim,fun v => isEmptyElim v,fun _ _ => Subsingleton.elim ..⟩
    | inr e =>
      have small : Nat.card {v // p v = i} ≤ M := by
        simpa using Nat.card_le_card_of_injective (fun v : {v // p v = i} => n v)
          (hn.comp Subtype.val_injective)
      exact S.valid _ _ small (fiberRoot hn hp i (Classical.choice e)) (hp.part i)
        _ (fun y => hw y)
  choose b hb force using sol
  let a (v : V) := b (p v) ⟨v,rfl⟩
  simp_rw [checks_iff]
  refine ⟨a,fun i => ?_,fun c hc => funext fun v => congrFun
    (force (p v) _ (hc (p v))) ⟨v,rfl⟩⟩
  have restrict : (fun v => a v.val) = b i := by
    funext v
    obtain ⟨x,rfl⟩ := v
    rfl
  rw [restrict]
  exact hb i

lemma total (hn : Injective n) (hp : Led G n p)
    (w : V → ℕ) {a} (h : Checks S G n p w a) (v : V) :
    S.total (a v) = ∑ z, if p z = p v then w z else 0 := by
  let u : {z // p z = p v} := ⟨v,rfl⟩
  have k := S.sound _ _ (fiberRoot hn hp _ u) (fun y => w y) (fun y => a y)
    ((checks_iff ..).mp h (p v)) u
  apply k.trans
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) w).symm

end SumProductProof.Separator.Block

end

