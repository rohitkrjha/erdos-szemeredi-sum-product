import CrossingProof.RoundCode

/- Chapter 8. §8.3. Tests for the first minimizing parent port, subtree totals, and equality along internal edges. The choice of a variable port uses four guarded tests. -/
set_option autoImplicit false
set_option maxHeartbeats 1420000
noncomputable section
open Classical
namespace SumProductProof.Separator.Fast

open SumProductProof.Graded
variable {M Q t n : ℕ} {σ : Type} {S : Source σ} {b : Budget}
lemma mask {α : Type} {c : Codec α} {e : σ → Env (Fin M × α)}
    (h : Info S 15 ((Codec.fin M).prod c) e) : Info S 17 c (fun s => Block.mask (e s)) := by
  have r (i : Port) : Access S 17 (c.prod port) (fun s => (Block.mask (e s)).nbr i) :=
    Access.ite ((h.nbr i).fst.eq h.self.fst) ((h.nbr i).snd.prod (h.side i))
      (h.self.snd.prod (port_const i))
  exact ⟨h.self.snd.mono (by decide),fun i => (r i).fst,fun i => (r i).snd⟩

lemma parentTest {e : σ → Env (Parent.Label M)} (h : Info S 17 (label M) e)
    {r : σ → Bool} (root : Query S 17 (fun s => r s = true)) :
    Query S 27 (fun s => Parent.Test (e s) (r s)) := by
  have a := h.self.fst.val
  have p := h.self.snd
  have b (i) := (h.nbr i).fst.val.add (.tiny 1)
  have bounds := Query.all ports (fun i => a.le (b i))
  have zero := root.imp ((a.eq (.tiny 0)).and (p.eq_const 0))
  have links := Query.all ports (fun i => (p.eq_const i).imp (a.eq (b i)))
  have chosen : Query S 22 (fun s =>
      Parent.depth (e s).self = Parent.depth ((e s).nbr (e s).self.2).1 + 1) := by
    apply links.congr
    exact fun s => ⟨fun g => g _ rfl,fun g i hpi => hpi ▸ g⟩
  have first := Query.all ports (fun i => (a.eq (b i)).imp (p.val.le (port_const i).val))
  have child : Query S 18 (fun s => r s = false) := root.not.congr (by simp)
  exact (bounds.and (zero.and (child.imp (chosen.and first)))).mono (by decide)

lemma sumTest {e : σ → Env (Round.sums M).alphabet} (h : Info S 17 (sumRow M) e)
    {r : σ → Bool} (root : Query S 17 (fun s => r s = true))
    {w : σ → ℕ} (weight : Amount S 35 w) :
    Query S 40 (fun s => (Round.sums M).test (e s) (r s) (w s)) := by
  have lab : Info S 17 (label M) (fun s => (e s).map Prod.fst) :=
    ⟨h.self.fst,fun i => (h.nbr i).fst,h.side⟩
  have read (i) : Amount S 22 (fun s => Parent.read (e s) i) := by
    have p := (h.nbr i).fst
    have send := (p.fst.val.eq (.tiny 0)).not.and ((h.side i).eq p.snd)
    exact Amount.ite send (h.nbr i).snd.fst.val (.tiny 0)
  have a := h.self.snd.fst.val
  have t := h.self.snd.snd
  have subtotal := a.eq (weight.add (add4 read))
  have common := Query.all ports fun i => t.eq (h.nbr i).snd.snd
  exact ((parentTest lab root).and subtotal).and ((root.imp (t.val.eq a)).and common)

end SumProductProof.Separator.Fast

end

