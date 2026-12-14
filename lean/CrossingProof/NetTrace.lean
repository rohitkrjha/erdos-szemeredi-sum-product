import CrossingProof.FlipSlot

/- Chapter 8. §8.5. A deterministic parallel network has a unique trace. Verify its initial values and all its transitions by reading only the local block and the specified neighbor. -/
set_option autoImplicit false
set_option maxHeartbeats 1460000
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec Bitonic
variable {s : Scale} {α σ : Type} {b h k w l : ℕ} {D : Signals σ}

structure Net (b : ℕ) (α : Type) where
  depth : ℕ
  axis : Fin depth → Fin b
  upd : Fin depth → Pos b → α → α → α
  run : Block b α → Fin (depth+1) → Block b α
  start (x) : run x 0 = x
  step (x) (t : Fin depth) (i : Pos b) :
    run x t.succ i = upd t i (run x t.castSucc i) (run x t.castSucc (flip (axis t) i))

namespace Net
def output (N : Net b α) (x : Block b α) : Block b α := N.run x (Fin.last _)

variable (N : Net (s.L+h) α)
abbrev Trace := Fin (N.depth+1) → Block h α
abbrev traceCodec (c : Codec α) : Codec N.Trace := pi fun _ => blockCodec h c

def trace (x : s.pid → Block h α) (p : s.pid) : N.Trace :=
  fun t j => N.run (flatten s h x) t (slot s h (p,j))

def Check (p : s.pid) (x : Block h α) (z : Dir s → N.Trace) :=
  (∀ j, z none 0 j = x j) ∧ ∀ t : Fin N.depth, ∀ j : Pos h,
    let a := partner s h (N.axis t) j
    z none t.succ j =
      N.upd t (slot s h (p,j)) (z none t.castSucc j) (z a.1 t.castSucc a.2)

lemma trace_check (x : s.pid → Block h α) (p : s.pid) :
    N.Check p (x p) (star (N.trace x) p) := by
  constructor
  · intro j
    exact (congrFun (N.start (flatten s h x)) (slot s h (p,j))).trans (flatten_slot x p j)
  intro t j
  dsimp only [star,trace,Function.comp_apply,look_none]
  rw [N.step,flip_slot]

lemma check_iff (x : s.pid → Block h α) (z : s.pid → N.Trace) :
    (∀ p, N.Check p (x p) (star z p)) ↔ z = N.trace x := by
  refine ⟨?_,by rintro rfl; exact N.trace_check _⟩
  intro ok
  funext p t j
  induction t using Fin.induction generalizing p j with
  | zero => exact ((ok p).1 j).trans ((N.trace_check x p).1 j).symm
  | succ t ih =>
    exact ((ok p).2 t j).trans ((congrArg₂ _ (ih _ _) (ih _ _)).trans
      ((N.trace_check x p).2 t j).symm)

def last (z : N.Trace) : Block h α := z (Fin.last _)
lemma last_trace (x : s.pid → Block h α) (p : s.pid) (i : Pos h) :
    N.last (N.trace x p) i = N.output (flatten s h x) (slot s h (p,i)) := rfl

variable {c : Codec α}

lemma fast_trace (a : c.Fast w k) :
    (N.traceCodec c).Fast w ((N.depth+1)*(2^h*(k+1)+1)) :=
  fast_pi_fin fun _ => fast_pi_fin fun _ => a

def cost (c : Codec α) (k l : ℕ) :=
  2^h*(c.len*(k+k+2)+1)+N.depth*(2^h*(c.len*(k+l+2)+1)+1)+1

def Quick (c : Codec α) (w : ℕ) (D : Signals σ) (p : σ → s.pid) (k l : ℕ) :=
  ∀ t j (u v : σ → α), c.Easy w D k u → c.Easy w D k v →
    c.Easy w D l (fun a => N.upd t (slot s h (p a,j)) (u a) (v a))

lemma test {p : σ → s.pid} {x : σ → Block h α} {z : σ → Dir s → N.Trace}
    (upd : N.Quick c w D p k l) (a : (blockCodec h c).Easy w D k x)
    (y : ∀ d, (N.traceCodec c).Easy w D k (fun t => z t d)) :
    Test w D (N.cost c k l) (fun t => N.Check (p t) (x t) (z t)) := by
  have get (d t j) : c.Easy w D k (fun r => z r d t j) := ((y d).apply t).apply j
  exact (test_all_fin fun j => (get none 0 j).eq (a.apply j)).and
    (test_all_fin fun i => test_all_fin fun j =>
      (get _ _ _).eq (upd i j _ _ (get _ _ _) (get _ _ _)))
end Net

end SumProductProof.Host

end

