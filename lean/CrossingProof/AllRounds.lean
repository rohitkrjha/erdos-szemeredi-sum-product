import CrossingProof.OneRound
import CrossingProof.RoundCount

/- Chapter 8. §8.3. A vertex reports the whole sequence of keys and a unique verified label for each transition. The initial and transition equations force the history. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator

open Function
abbrev Label (M t : ℕ) := (Fin (t+1) → Fin M) × (Fin t → Round.Label M)
variable {M t : ℕ}

def Test (Q : ℕ) (e : Env (Fin M × Label M t)) :=
  e.self.2.1 0 = e.self.1 ∧
  ∀ i : Fin t,
    Round.Test Q (e.map fun x => (x.1,x.2.1 i.castSucc,x.2.2 i)) ∧
    e.self.2.1 i.succ = Round.merge (e.self.2.2 i)

def key (r : Label M t) := r.1 (Fin.last t)

variable {V : Type} [Fintype V] (G : Map V) (n : V → Fin M)

def Valid (Q : ℕ) (a : V → Label M t) := ∀ v, Test Q (G.env (fun u => (n u,a u)) v)

lemma certificate (hn : Injective n) (Q : ℕ) (hq : 0 < Q)
    {a b K : ℕ} (ha : 2*a ≤ Q) (hb : 8*a ≤ 2^b) (ht : 100*b ≤ t)
    (hK : 65^t * (Q*4+1) ≤ K) :
    (∃! s : V → Label M t, Valid G n Q s) ∧
      ∀ s : V → Label M t, Valid G n Q s → Cut G n (key ∘ s) a K := by
  let State := {p // Led G n p}
  choose c ok only using fun p : State => Round.valid Q hn p.property
  choose f step nxt using fun p : State => Round.step Q hq hn p.property (ok p)
  let first : State := ⟨n,Led.base G n hn⟩
  let run (p : State) : State := ⟨fun v => f p (p.val v),(step p).led p.property⟩
  let P : ℕ → State := Nat.rec first (fun _ => run)
  let s (v : V) : Label M t := (fun i => (P i.val).val v,fun i => c (P i.val) v)
  have nextKey i v : (P (i+1)).val v = Round.merge (c (P i) v) := (nxt (P i) v).symm
  have pass : Valid G n Q s := fun v => ⟨rfl,fun i => ⟨ok (P i.val) v,nextKey i.val v⟩⟩
  have force (w : V → Label M t) (h : Valid G n Q w) : w = s := by
    let A (i : Fin (t+1)) := (fun v => (w v).1 i) = (P i.val).val
    have data (i : Fin t) (a : A i.castSucc) :
        (fun v => (w v).2 i) = c (P i.val) := by
      apply only (P i.val)
      change (fun v => (w v).1 i.castSucc) = (P i.val).val at a
      rw [← a]
      exact fun v => ((h v).2 i).1
    have all i : A i := by
      induction i using Fin.induction with
      | zero => exact funext fun v => (h v).1
      | succ i ih =>
        exact funext fun v => (((h v).2 i).2.trans (congrArg Round.merge
          (congrFun (data i ih) v))).trans (nextKey i.val v).symm
    exact funext fun v => Prod.ext (funext fun i => congrFun (all i) v)
      (funext fun i => congrFun (data i (all _)) v)
  refine ⟨⟨s,pass,force⟩,fun w hw => ?_⟩
  rw [force w hw]
  exact iterates G n hn (fun t => (P t).val) rfl
    (fun i _ => ⟨_,step (P i),rfl⟩) ha hb ht hK

end SumProductProof.Separator

end

