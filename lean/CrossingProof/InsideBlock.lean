import CrossingProof.LocalChecks
import CrossingProof.CutGoal

/- Chapter 8. §8.3. The local test inside a block replaces an external edge by a fixed port. The leader is its unique root whenever the block is occupied. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator.Block

open Function Finset
variable {M B : ℕ} {V A : Type} {G : Map V} {n p : V → Fin M}

def mask (e : Env (Fin M × A)) : Env A :=
  ⟨e.self.2,fun t => if (e.nbr t).1.1 = e.self.1 then ((e.nbr t).1.2,(e.nbr t).2)
    else (e.self.2,t)⟩

lemma masked (G : Map V) (p : V → Fin M) (a : V → A)
    (i : Fin M) (x : {v // p v = i}) :
    mask (G.env (fun v => (p v,a v)) x) =
      (G.induce (p · = i)).env (fun v => a v.val) x := by
  refine Env.ext rfl ?_
  funext j
  simp only [mask,Map.env_self,Map.env_nbr,x.property]
  split
  next h => rw [G.induce_flip_of_pos _ (x,j) h]
  next h => rw [G.induce_flip_of_neg _ (x,j) h]

lemma fiberRoot (hn : Injective n) (hp : Led G n p) (i) (x : {v // p v = i}) :
    ∃! v : {v // p v = i}, decide (n v = p v) = true := by
  obtain ⟨w,hw,ew⟩ := hp.leader x
  have root : n w = i := ew.trans x.property
  simp only [decide_eq_true_eq,show ∀ v : {v // p v = i}, p v = i from Subtype.property]
  exact ⟨⟨w,hw.trans x.property⟩,root,fun _ e => Subtype.ext (hn (e.trans root.symm))⟩

variable (S : SumScheme M B)

def Checks (G : Map V) (n p : V → Fin M) (w : V → ℕ) (a : V → S.alphabet) :=
  ∀ v, S.test (mask (G.env (fun v => (p v,a v)) v)) (decide (n v = p v)) (w v)

def Within (G : Map V) (n p : V → Fin M) (w : V → ℕ)
    (i) (a : {v // p v = i} → S.alphabet) :=
  ∀ v, S.test ((G.induce (p · = i)).env a v) (decide (n v = p v)) (w v)

lemma checks_iff (G : Map V) (n p : V → Fin M) (w : V → ℕ) (a) :
    Checks S G n p w a ↔ ∀ i, Within S G n p w i (fun v => a v.val) := by
  simp_rw [Within,← masked]
  exact ⟨fun h _ v => h v,fun h v => h (p v) ⟨v,rfl⟩⟩

end SumProductProof.Separator.Block

end

