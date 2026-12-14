import CrossingProof.EulerMinor

/- Chapter 8. §8.3. Formal panel condition using the disk identity, following the port convention of OpenAI's Diagonal. A panel always satisfies the zero-defect minor bound. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map

open Function
variable {V W : Type} {G : Map V} {b k : ℕ} {terminal : V → Option (Fin b)}

structure Panel (G : Map V) {b : ℕ} (terminal : V → Option (Fin b)) : Prop where
  preconn : G.Preconn
  each : ∀ i : Fin b, ∃! v, terminal v = some i
  stub : ∀ v, terminal v ≠ none → G.flip (v,0) = (v,0)
  disk_of : ∀ r : Fin b → V, (∀ i, terminal (r i) = some i) →
    G.Disk (List.ofFn fun i => (r i,0))

lemma Flow.closed {u : Dart V → Plane} (h : G.Flow [] u)
    {d} (e : G.flip d = d) : u d = 0 := by
  have g := h.neg d (by simp)
  rw [e] at g
  exact Prod.ext (neg_eq_self.mp (congrArg Prod.fst g.symm))
    (neg_eq_self.mp (congrArg Prod.snd g.symm))

lemma Disk.closed {l} (h : G.Disk l) (fixed : ∀ d ∈ l, G.flip d = d) : G.Disk [] := by
  intro u hu
  rw [h u ⟨hu.sum,fun d _ => hu.neg d (by simp)⟩]
  change area (l.map u) = 0
  clear h
  induction l with
  | nil => rfl
  | cons d t ih =>
    have z := hu.closed (fixed d (by simp))
    simp [ih fun a ha => fixed a (by simp [ha]),z,wedge]

lemma Disk.limited (h : G.Disk []) : G.Limited k :=
  ⟨0,fun u g _ => h u g⟩

namespace Panel
variable (h : G.Panel terminal)

def root (i : Fin b) : V := (h.each i).exists.choose
lemma terminal_root (i : Fin b) : terminal (h.root i) = some i := (h.each i).exists.choose_spec
lemma eq_root {v : V} {i} (e : terminal v = some i) : v = h.root i :=
  (h.each i).unique e (h.terminal_root i)
lemma root_injective : Injective h.root := fun i j e =>
  Option.some.inj (by rw [← h.terminal_root i,← h.terminal_root j,e])
@[simp] lemma flip_root (i : Fin b) : G.flip (h.root i,0) = (h.root i,0) :=
  h.stub _ (by rw [h.terminal_root]; simp)
lemma disk : G.Disk (List.ofFn fun i => (h.root i,0)) := h.disk_of h.root h.terminal_root
include h
lemma limited : G.Limited 0 := by
  apply Disk.limited
  refine h.disk.closed ?_
  intro d hd
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
  exact h.flip_root i
lemma sparse [Finite V] : G.Sparse 0 := h.limited.sparse
end Panel

end SumProductProof.Map

end

