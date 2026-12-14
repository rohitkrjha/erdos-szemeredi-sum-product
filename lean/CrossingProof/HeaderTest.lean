import CrossingProof.BlockTotals

/- Chapter 8. §8.3. Local equations for data shared by a connected part and checked by sums of bounded vertex contributions. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator.Block

open Function Finset
variable {M B : ℕ} {V A : Type} {G : Map V} {n p : V → Fin M}

structure System (M B : ℕ) (A T : Type) where
  weight : Env (Fin M × A) → T → ℕ
  bound : ∀ e t, weight e t ≤ B
  check : Fin M → A → (T → ℕ) → Prop

variable {T : Type} (S : SumScheme M B) (R : System M B A T)

def pay (G : Map V) (p : V → Fin M) (a : V → A) (t : T) (v : V) :=
  R.weight (G.env (fun v => (p v,a v)) v) t

def tot [Fintype V] (G : Map V) (p : V → Fin M) (a : V → A) (i : Fin M) (t : T) :=
  ∑ v, if p v = i then pay R G p a t v else 0

def Solution [Fintype V] (G : Map V) (p : V → Fin M) (a : Fin M → A) :=
  ∀ i, R.check i (a i) (tot R G p (a ∘ p) i)

abbrev Label (A T : Type) := A × (T → S.alphabet)

def Test (e : Env (Fin M × Fin M × Label S A T)) :=
  let b := e.map fun x => (x.2.1,x.2.2.1)
  (∀ i, (b.nbr i).1.1 = b.self.1 → b.self.2 = (b.nbr i).1.2) ∧
  (∀ t, S.test (mask (e.map fun x => (x.2.1,x.2.2.2 t)))
    (decide (e.self.1 = b.self.1)) (R.weight b t)) ∧
  R.check b.self.1 b.self.2 (fun t => S.total (e.self.2.2.2 t))

def Valid (G : Map V) (n p : V → Fin M) (c : V → Label S A T) :=
  ∀ v, Test S R (G.env (fun u => (n u,p u,c u)) v)

variable {S R} {c : V → Label S A T}

lemma Valid.agree (a : Valid S R G n p c) (h : Led G n p)
    {x y : V} (e : p x = p y) : (c x).1 = (c y).1 := by
  apply (h.part (p y) ⟨x,e⟩ ⟨y,rfl⟩).const (fun v => (c v).1)
  intro d
  by_cases z : p (G.flip (d.1.val,d.2)).1 = p y
  · rw [G.induce_flip_of_pos _ d z]
    exact (a d.1).1 _ (z.trans d.1.property.symm)
  rw [G.induce_flip_of_neg _ d z]

lemma Valid.chk (a : Valid S R G n p c) (t) :
    Checks S G n p (pay R G p (fun v => (c v).1) t) (fun v => (c v).2 t) :=
  fun v => (a v).2.1 t

end SumProductProof.Separator.Block

end

