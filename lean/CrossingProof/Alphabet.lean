import CrossingProof.TreeDisk
import CrossingProof.GraftTable
import CrossingProof.NumberedTrees

/- Chapter 8. §8.2. A boundary message has two components. A shared index uses the same value in both directions. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

open Crossing
abbrev Msg (w : ℕ) := Label w × Label w
abbrev Bdy (w s : ℕ) := Fin s → Msg w
variable {w s : ℕ}

def send (m : Msg w) : Signal := (m.1.val,m.2.val)
def diag (i : Label w) : Signal := (i.val,i.val)
def encode (x : Bdy w s) : Fin s → Signal := send ∘ x

lemma send_inj : Function.Injective (@send w) := by
  intro i j e
  exact Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e))
lemma diag_inj : Function.Injective (@diag w) :=
  fun _ _ h => Fin.ext (congrArg Prod.fst h)
@[simp] lemma diag_swap (i : Label w) : (diag i).swap = diag i := rfl

def Fits (w : ℕ) (m : Signal) := m.1 < 2^w ∧ m.2 < 2^w

lemma Fits.mono {v : ℕ} {m : Signal} (h : Fits v m) (k : v ≤ w) : Fits w m := by
  have z := Nat.pow_le_pow_right (show 0 < 2 by decide) k
  exact ⟨h.1.trans_le z,h.2.trans_le z⟩

lemma fits_send (x : Msg w) : Fits w (send x) := ⟨x.1.isLt,x.2.isLt⟩
lemma fits_diag (x : Label w) : Fits w (diag x) := ⟨x.isLt,x.isLt⟩

namespace Node

def port (i : Port) := ((),i)
def legs (k : ℕ) := (List.ofFn port).take k

@[simp] lemma mem_legs {k : ℕ} (p : Port) : port p ∈ legs k ↔ p.val < k := by
  constructor
  · intro h
    obtain ⟨i,hi,s⟩ := List.getElem_of_mem h
    have e : i = p.val := by
      simp only [legs,List.getElem_take,List.getElem_ofFn] at s
      exact congrArg Fin.val (congrArg Prod.snd s)
    rw [← e]
    have a : i < min k 4 := by simpa [legs] using hi
    exact (lt_min_iff.mp a).1
  intro h
  have k' : p.val < (legs k).length := by simp [legs,h,p.isLt]
  exact List.mem_iff_getElem.mpr ⟨_,k',by simp only [legs,List.getElem_take,List.getElem_ofFn,Fin.eta]⟩

variable {I : Type} [Finite I] (f : I → List Signal) (g : I → ℤ)

def box : Network Unit :=
  ⟨⟨id,fun _ => rfl⟩,fun _ => ⟨I,fun i p => (f i)[p.val]?.getD (0,0),g⟩⟩

lemma small {d : ℕ} (hc : Nat.card I ≤ 2^d) (hf : ∀ i, ∀ x ∈ f i, Fits d x)
    (hg : ∀ i, |g i| ≤ 1) : ∀ v, ((box f g).rule v).Small d := by
  have h (i : I) (p : Port) : Fits d ((f i)[p.val]?.getD (0,0)) := by
    by_cases k : p.val < (f i).length
    · rw [List.getElem?_eq_getElem k]
      exact hf _ _ (List.getElem_mem k)
    rw [List.getElem?_eq_none (not_lt.mp k)]
    exact ⟨Nat.two_pow_pos _,Nat.two_pow_pos _⟩
  exact fun _ => ⟨hc,fun i p => (h i p).1,fun i p => (h i p).2,hg⟩

end Node

end SumProductProof.Patch

end

