import CrossingProof.RoundAlphabet
import CrossingProof.ForcedRound

/- Chapter 8. §8.3. Construct the unique equation solution and compile it. The verified new keys give one of the mergers for which the size and cut estimates were proved. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator.Round

open Function Finset
variable {M : ℕ} {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)

lemma solved {n : V → Fin M} (hn : Injective n) :
    ∃! h, Block.Solution (system M Q) G p h := by
  have small i : vol p i ≤ M := by
    rw [vol_card]
    simpa using Nat.card_le_card_of_injective (fun v : {v // p v = i} => n v)
      (hn.comp Subtype.val_injective)
  let data i : Data M :=
    (⟨vol p i,Nat.lt_succ_of_le (small i)⟩,⟨degree G p i,Nat.lt_succ_of_le
      ((degree_le ..).trans (Nat.mul_le_mul_left _ (small i)))⟩)
  obtain ⟨f,hf,force⟩ := rule G p Q
  let a (i) : Header M := (f i,data i,targets G p i,data ∘ targets G p i)
  simp_rw [solution_iff]
  refine ⟨a,⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,hf⟩,?_⟩
  rintro b ⟨hv,hd,ht,hc,hr⟩
  have eq i : own (b i) = data i := Prod.ext (Fin.ext (hv i)) (Fin.ext (hd i))
  funext i
  exact Prod.ext (congrFun (force _ hr) i)
    (Prod.ext (eq i) (Prod.ext (ht i) (funext fun k => (hc i k).trans (eq _))))

variable {G p} {n : V → Fin M}

lemma valid (hn : Injective n) (hp : Led G n p) : ∃! c, Valid G n p Q c :=
  Block.compile (sums M) hn hp (solved G p Q hn)

lemma step (hq : 0 < Q) (hn : Injective n) (hp : Led G n p) {c}
    (a : Valid G n p Q c) : ∃ f, Step G p Q f ∧ ∀ v, merge (c v) = f (p v) := by
  obtain ⟨h,ok,eq⟩ := Block.Valid.solution (S:=sums M) a hn hp (solved G p Q hn).exists
  have rule := ((solution_iff ..).mp ok).2.2.2.2
  exact ⟨_,rule.step hq,fun v => congrArg Prod.fst (congrFun eq v)⟩

end SumProductProof.Separator.Round

end

