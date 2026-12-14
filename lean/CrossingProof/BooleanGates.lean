import CrossingProof.BitCost

/- Chapter 8. §8.3. One-, two- and three-input gates and conditional selection with explicit costs. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

lemma Makes.gateFin (h : Makes w S k D) {n} (hn : n ≤ max 4 w)
    (a : Fin n → σ → Bool) (ha : ∀ i, a i ∈ D) (f : (Fin n → Bool) → Bool) :
    Bit w S (k+1) (fun s => f (a · s)) :=
  h.trans (.step hn a (fun i => .inl (ha i)) f
    (.stop (Set.singleton_subset_iff.mpr (.inl (Set.mem_insert ..)))))

namespace Bit
variable {a b c : σ → Bool}

lemma map (h : Bit w S k a) (f : Bool → Bool) : Bit w S (k+1) (fun s => f (a s)) :=
  Makes.gateFin h (n:=1) (by omega) (fun _ => a) (by simp) (fun x => f (x 0))

lemma map₂ (h : Bit w S k a) (g : Bit w S l b) (f : Bool → Bool → Bool) :
    Bit w S (k+l+1) (fun s => f (a s) (b s)) :=
  (Makes.union h g).gateFin (n:=2) (by omega) ![a,b] (by simp [Fin.forall_fin_two])
    (fun x => f (x 0) (x 1))

lemma map₃ (h : Bit w S k a) (g : Bit w S l b) (r : Bit w S m c)
    (f : Bool → Bool → Bool → Bool) : Bit w S (k+l+m+1) (fun s => f (a s) (b s) (c s)) :=
  ((Makes.union h g).union r).gateFin (n:=3) (by omega) ![a,b,c]
    (by simp [Fin.forall_fin_succ]) (fun x => f (x 0) (x 1) (x 2))

lemma not (h : Bit w S k a) : Bit w S (k+1) (fun s => !(a s)) := h.map _
lemma and (h : Bit w S k a) (g : Bit w S l b) : Bit w S (k+l+1) (fun s => a s && b s) :=
  h.map₂ g _
lemma or (h : Bit w S k a) (g : Bit w S l b) : Bit w S (k+l+1) (fun s => a s || b s) :=
  h.map₂ g _
lemma eq (h : Bit w S k a) (g : Bit w S l b) : Test w S (k+l+1) (fun s => a s = b s) :=
  (h.map₂ g (· == ·)).test.congr (by simp)

lemma ite {P : σ → Prop} [DecidablePred P] (h : Test w S k P)
    (g : Bit w S l a) (u : Bit w S m b) :
    Bit w S (k+l+m+1) (fun s => if P s then a s else b s) :=
  (h.bit.map₃ g u (fun t x y => if t then x else y)).congr (by simp)

end Bit

end SumProductProof

end

