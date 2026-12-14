import CrossingProof.WordOrdering
import CrossingProof.LookupBits

/- Chapter 8. §8.6. For a short code the whole codeword can be the input to one table gate. Values on unused words are arbitrary. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

variable {σ α : Type} {S : Signals σ} {w k : ℕ} {c : Codec α} {x : σ → α}

lemma Codec.Easy.tableBit (u : c.Easy w S k x) (short : c.len ≤ w) (p : α → Bool) :
    Bit w S (c.len*k+1) (fun t => p (x t)) := by
  let read (a : α) (i : Fin c.len) := c.val a (c.pos.symm i)
  have inj : Function.Injective read := by
    intro a b e
    exact c.inj (funext fun j => by simpa [read] using congrFun e (c.pos j))
  let f := Function.extend read p (fun _ => false)
  have r := u.make.gateFin (short.trans (le_max_right _ _))
    (fun i t => read (x t) i) (fun i => ⟨c.pos.symm i,rfl⟩) f
  change Bit _ _ _ (fun t => f (read (x t))) at r
  simpa only [f,inj.extend_apply] using r

lemma Codec.Easy.tableTest (u : c.Easy w S k x) (short : c.len ≤ w) (p : α → Prop) :
    Test w S (c.len*k+1) (fun t => p (x t)) := u.tableBit short (fun a => decide (p a))

lemma Codec.Easy.renumber {n m : ℕ} {a : σ → Fin n} (u : (fin n).Easy w S k a)
    (h : n ≤ m) : (fin m).Easy w S k (fun t => Fin.castLE h (a t)) :=
  easy_fin_iff.mpr u.fin_val

end SumProductProof

end

