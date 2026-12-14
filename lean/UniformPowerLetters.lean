import SimulationBatches

/- Take equal powers of individual letters before applying a simulation. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

open Dyad
variable {X Y : Type} [Finite X] [Finite Y] {P : Board S X} {Q : Board S Y}
    {f : X → ℤ} {g : Y → ℤ} {a b c d : ℕ} {r s : ℝ}

open Filter
variable {ε δ : ℝ}

namespace Menu

def Raises (A B : Menu S) (m : ℕ) := ∀ x ∈ A.val, Gives B (x^m)

lemma Raises.basic (A : Menu S) (m : ℕ) : Raises A (A^m) m :=
  fun _ h => (Gives.of_mem h).pow _

lemma Raises.alt {C L : Menu S} (h : Raises A B m) (k : Raises C L m) :
    Raises (Menu.alt A C) (Menu.alt B L) m := by
  intro x hx
  exact gives_alt.mpr ((Finset.mem_union.mp hx).imp (h x) (k x))

lemma Raises.mul {C L : Menu S} (h : Raises A B m) (k : Raises C L m) :
    Raises (A*C) (B*L) m := by
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_mul.mp hx
  rw [mul_pow]
  exact (h _ hy).mul (k _ hz)

lemma Raises.power (h : Raises A B m) (n : ℕ) : Raises (A^n) (B^n) m := by
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero] at hx
    rw [mem_one.mp hx,one_pow]
    exact Gives.minimum _
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul h

lemma Raises.get (h : Raises A B m) (g : Gives A x) : Gives B (x^m) := by
  obtain ⟨y,k,l⟩ := g
  exact (h _ k).weaker (Tile.power_mono l m)

end Menu

def raised (D : Finset (ℕ × Tile S)) (m : ℕ) := D.image (fun d => (d.1,d.2^m))

lemma Valid.raised (hd : Valid D A) (h : Menu.Raises A B m) :
    Valid (Ledger.raised D m) B := by
  intro d hd'
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hd'
  exact ⟨(hd _ hv).1,(h.power _).get (hd _ hv).2⟩

lemma Word.raised (h : Word D n x) (m : ℕ) : Word (Ledger.raised D m) n (x^m) := by
  induction h with
  | nil => rw [one_pow];exact nil
  | @step i j x y _ t ih =>
    rw [mul_pow]
    exact ih.step (Finset.mem_image.mpr ⟨_,t,rfl⟩)

end
end Ledger
