import MenuOperations
import SingleTileOrder

/- Allow any exact rational restriction of a menu entry. This is the one-step relation on blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Menu
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R T : Type} {A B C D : Menu S} {x y : Tile S} {m n : ℕ}

def Gives (A : Menu S) (x : Tile S) := ∃ y ∈ A.val, x ≤ y

def Refines (A B : Menu S) := ∀ x ∈ A.val, Gives B x

lemma mem_mul : x ∈ (A*B).val ↔ ∃ y ∈ A.val, ∃ z ∈ B.val, y*z = x :=
  Finset.mem_mul

lemma mem_one : x ∈ (1 : Menu S).val ↔ x = 1 := Finset.mem_one

@[simp] lemma gives_just : Gives (just y) x ↔ x ≤ y := by simp [Gives]

@[simp] lemma gives_alt : Gives (alt A B) x ↔ Gives A x ∨ Gives B x := by
  simp only [Gives,alt_val,Finset.mem_union,or_and_right,exists_or]

lemma Gives.of_mem (h : x ∈ A.val) : Gives A x := ⟨x,h,le_rfl⟩

lemma Gives.weaker (h : Gives A x) (k : y ≤ x) : Gives A y := by
  obtain ⟨t,p,q⟩ := h
  exact ⟨_,p,k.trans q⟩

lemma Gives.minimum (A : Menu S) : Gives A 1 := by
  obtain ⟨t,p⟩ := nonempty A
  exact ⟨_,p,Tile.scalar t⟩

lemma Gives.mul (h : Gives A x) (k : Gives B y) : Gives (A*B) (x*y) := by
  obtain ⟨u,p,q⟩ := h
  obtain ⟨v,a,b⟩ := k
  exact ⟨_,mem_mul.mpr ⟨_,p,_,a,rfl⟩,Tile.pair_mono q b⟩

lemma Gives.pow (h : Gives A x) (n : ℕ) : Gives (A^n) (x^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact minimum _
  | succ n ih => simpa only [pow_succ] using ih.mul h

lemma Gives.up (h : Gives A x) (k : Refines A B) : Gives B x := by
  obtain ⟨u,p,q⟩ := h
  exact (k _ p).weaker q

lemma Gives.send (h : Gives A x) (f : S → R) :
    Gives (Menu.send f A) (Tile.send f x) := by
  obtain ⟨u,p,q⟩ := h
  exact ⟨_, Finset.mem_image.mpr ⟨_,p,rfl⟩,Tile.send_mono f q⟩

lemma Refines.incl (h : A.val ⊆ B.val) : Refines A B :=
  fun _ p => Gives.of_mem (h p)

lemma Refines.refl (A : Menu S) : Refines A A := incl (Finset.Subset.refl _)

lemma Refines.trans (h : Refines A B) (k : Refines B C) : Refines A C :=
  fun x p => (h x p).up k

lemma Refines.alt (h : Refines A B) (k : Refines C D) :
    Refines (Menu.alt A C) (Menu.alt B D) := by
  intro x hx
  exact gives_alt.mpr ((Finset.mem_union.mp hx).imp (h x) (k x))

lemma Refines.mul (h : Refines A B) (k : Refines C D) : Refines (A*C) (B*D) := by
  intro x hx
  obtain ⟨u,l,v,p,rfl⟩ := mem_mul.mp hx
  exact (h _ l).mul (k _ p)

lemma Refines.send (h : Refines A B) (f : S → R) :
    Refines (Menu.send f A) (Menu.send f B) := by
  intro x hx
  obtain ⟨u,l,rfl⟩ := Finset.mem_image.mp hx
  exact (h _ l).send f

lemma Refines.pow (h : Refines A B) (n : ℕ) : Refines (A^n) (B^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact refl _
  | succ n ih => simpa only [pow_succ] using ih.mul h


end
end Ledger.Menu
