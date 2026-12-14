import CrossingProof.SiteMix

/- Chapter 8. §8.2. Store all parallel wires as one pair of local readouts. Pulling out some of their bits leaves the rest available. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

open Crossing

@[ext] structure Edge (N : ℕ) where
  src : ℕ
  tgt : ℕ
  le : src ≤ tgt
  lt : tgt < N

variable {X Y : Space} {N w s : ℕ} {e : Edge N}

def Edge.code (e : Edge N) : Fin N × Fin N :=
  (⟨e.src,e.le.trans_lt e.lt⟩,⟨e.tgt,e.lt⟩)

lemma Edge.inj : Function.Injective (@Edge.code N) := by
  intro a b h
  exact Edge.ext (congrArg Fin.val (congrArg Prod.fst h))
    (congrArg Fin.val (congrArg Prod.snd h))

instance : Fintype (Edge N) := Fintype.ofInjective _ Edge.inj
lemma card_edge : Fintype.card (Edge N) ≤ N*N := by
  simpa using Fintype.card_le_of_injective _ (@Edge.inj N)

def Edge.cuts (S : Slice) (e : Edge N) : Bool := S e.src != S e.tgt

structure Strand (X : Space) (e : Edge N) where
  d : ℕ
  a : X.el → Label d
  b : X.el → Label d
  la : Local e.src a
  lb : Local e.tgt b

def Strand.Ok (f : Strand X e) (x : X.el) := f.a x = f.b x

def pack (k l : ℕ) : Label k × Label l ≃ Label (k+l) :=
  Fintype.equivOfCardEq (by simp [Label,pow_add])

def Strand.merge (f g : Strand X e) : Strand X e :=
  ⟨f.d+g.d,_,_,(f.la.pair g.la).post (pack ..),(f.lb.pair g.lb).post (pack ..)⟩

lemma Strand.merge_ok (f g : Strand X e) (x) : (f.merge g).Ok x ↔ f.Ok x ∧ g.Ok x :=
  by simp [merge,Ok]

lemma Strand.peel (f : Strand X e) {k : ℕ} (h : k ≤ f.d) :
    ∃ (a b : X.el → Label k) (r : Strand X e),
      Local e.src a ∧ Local e.tgt b ∧ f.d = r.d+k ∧ ∀ x, f.Ok x ↔ r.Ok x ∧ a x = b x := by
  let code : Label f.d ≃ Label (f.d-k) × Label k :=
    Fintype.equivOfCardEq (by simp [Label,← pow_add,h])
  let r : Strand X e := ⟨_,_,_,f.la.post (Prod.fst ∘ code),f.lb.post (Prod.fst ∘ code)⟩
  exact ⟨_,_,r,f.la.post (Prod.snd ∘ code),f.lb.post (Prod.snd ∘ code),
    (Nat.sub_add_cancel h).symm,fun x => code.injective.eq_iff.symm.trans Prod.ext_iff⟩

structure Web (N : ℕ) (X : Space) where
  strand : ∀ e : Edge N, Strand X e

namespace Web
variable (W : Web N X)

def d (e : Edge N) := (W.strand e).d
def Ok (x : X.el) : Prop := ∀ e, (W.strand e).Ok x
def cost (f : Edge N → ℕ) : ℕ := ∑ e, W.d e * f e
def Fat (k a b : ℕ) : Prop := ∃ e, e.src = a ∧ e.tgt = b ∧ k ≤ W.d e

def pull {g : Y.el → X.el} (h : Preserves g) : Web N Y :=
  ⟨fun e => ⟨_,_,_,(W.strand e).la.pull h,(W.strand e).lb.pull h⟩⟩

lemma ok_pull {g : Y.el → X.el} (h : Preserves g) (y) : (W.pull h).Ok y ↔ W.Ok (g y) :=
  Iff.rfl
lemma cost_pull {g : Y.el → X.el} (h : Preserves g) (f) : (W.pull h).cost f = W.cost f := rfl

def blank (N : ℕ) (X : Space) : Web N X :=
  ⟨fun _ => ⟨0,fun _ => 0,fun _ => 0,fun _ _ _ => by simp,fun _ _ _ => by simp⟩⟩

lemma blank_ok (x : X.el) : (blank N X).Ok x := fun _ => rfl
lemma blank_cost (f) : (blank N X).cost f = 0 := by simp [cost,d,blank]

end Web

end SumProductProof.Patch

end

