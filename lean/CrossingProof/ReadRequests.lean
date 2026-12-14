import CrossingProof.BookTrace
import CrossingProof.BasicCodes

/- Chapter 8. §8.5. One request contains a gate number, its complete predecessor list and its proposed argument and result bits. Entry zero enforces the output. Only the designated list of predecessors is authorized. -/
set_option autoImplicit false
set_option maxHeartbeats 1620000
noncomputable section
open Classical
namespace SumProductProof.CircuitBook

variable {I J σ τ : Type} {k q w : ℕ}

abbrev Pins (I : Type) (k q : ℕ) := Fin q → Link I k
abbrev Script (I : Type) (k q : ℕ) := (Fin (k+1) → Pins I k q) × Read (k+1)
abbrev Request (I : Type) (k q : ℕ) := Fin (k+1) × Pins I k q × Read q × Bool

def request (x : I → Bool) (s : Script I k q) (i : Fin (k+1)) : Request I k q :=
  (i,s.1 i,(fun j => fetch x (fun u : Fin k => s.2 u.succ) (s.1 i j)),s.2 i)

def controls (b : Book I k q) (o : Link I k) : Fin (k+1) → Pins I k q :=
  Fin.cons (fun _ => o) b.pred

def gold (b : Book I k q) (o : Link I k) (y : Read k) : Script I k q :=
  (controls b o,Fin.cons false y)

def table (b : Book I k q) (o : Link I k) (hq : 0 < q) (a : Request I k q) : Prop :=
  a.2.1 = controls b o a.1 ∧
    Fin.cases (motive:=fun _ => Prop) (a.2.2.1 ⟨0,hq⟩ = true ∧ a.2.2.2 = false)
      (fun i => b.fn i a.2.2.1 = a.2.2.2) a.1

lemma table_iff (b : Book I k q) (o : Link I k) (hq : 0 < q)
    (x : I → Bool) (s : Script I k q) :
    (∀ i, table b o hq (request x s i)) ↔ ∃ y, b.Check x y ∧ fetch x y o = true ∧ gold b o y = s := by
  constructor
  · intro h
    let y : Read k := fun i => s.2 i.succ
    have ctrl : s.1 = controls b o := funext fun i => (h i).1
    have top := (h 0).2
    simp only [request,ctrl,controls,Fin.cons_zero,Fin.cases_zero] at top
    refine ⟨y,fun i => ?_,top.1,Prod.ext ctrl.symm ?_⟩
    · have t := (h i.succ).2
      simp only [request,ctrl,controls,Fin.cons_succ,Fin.cases_succ] at t
      exact t
    · change Fin.cons false y = s.2
      rw [← top.2]
      exact Fin.cons_self_tail _
  · rintro ⟨y,a,e,rfl⟩ i
    cases i using Fin.cases with
    | zero => simp [table,request,gold,controls,e]
    | succ i => simp [table,request,gold,controls,a i]

lemma trace {c : Codec σ} {R : σ → Prop} (wq : max 4 w ≤ q) (h : Test w c.src k R) :
    ∃ (ok : Request c.idx k q → Prop) (code : σ → Script c.idx k q),
      ∀ x s, (∀ i, ok (request (c.val x) s i)) ↔ R x ∧ code x = s := by
  have read : ∀ u ∈ c.src, ∃ i, ∀ t, c.val t i = u t := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i,fun _ => rfl⟩
  obtain ⟨b,v,a,g⟩ := compile wq h read
  obtain ⟨o,e⟩ := g _ (Set.mem_singleton _)
  refine ⟨table b o (by omega),fun x => gold b o (v x),fun x s => ?_⟩
  rw [table_iff]
  simp [a,e]

end SumProductProof.CircuitBook

end

