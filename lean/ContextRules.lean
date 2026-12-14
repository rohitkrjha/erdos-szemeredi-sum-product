import UniformSimulation
import PriceSpace

/- Close the simulation order under arbitrary mergers and polynomial contexts. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Menu
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R T : Type} {A B C D : Menu S} {x y : Tile S} {m n : ℕ}

def Compare (A B : Menu S) :=
  ∀ {R : Type} [Finite R] [Nonempty R] (f : S → R) (C D : Menu R),
    Sim (alt (send f A * C) D) (alt (send f B * C) D)

lemma Refines.compare (h : Refines A B) : Compare A B :=
  fun f C D => Sim.basic (((h.send f).mul (refl C)).alt (refl D))

lemma Compare.send (h : Compare A B) (f : S → R) :
    Compare (Menu.send f A) (Menu.send f B) := by
  intro T _ _ g C D
  rw [send_send,send_send]
  exact h _ C D

lemma Compare.sim [Finite S] [Nonempty S] (h : Compare A B) : Sim A B := by
  have k := h id 1 A
  have t := h id 1 B
  simp only [send_id,mul_one,alt_alt] at k t
  rw [alt_comm] at t
  exact k.trans t

lemma Compare.trans (h : Compare A B) (k : Compare B C) : Compare A C :=
  fun f X Y => (h f X Y).trans (k f X Y)

lemma Compare.put (h : Compare A B) (C : Menu S) : Compare (A*C) (B*C) := by
  intro R _ _ f X Y
  rw [map_mul,map_mul,mul_assoc,mul_assoc]
  exact h _ _ _

lemma Compare.plus (h : Compare A B) (C : Menu S) :
    Compare (alt A C) (alt B C) := by
  intro R _ _ f X Y
  rw [send_alt,send_alt,alt_mul,alt_mul,alt_assoc,alt_assoc]
  exact h _ _ _

lemma compare_alt : Compare (alt A B) C ↔ Compare A C ∧ Compare B C := by
  constructor
  · exact fun h => ⟨Compare.trans (Refines.compare (Refines.incl (A:=A) (B:=alt A B) Finset.subset_union_left)) h,
      Compare.trans (Refines.compare (Refines.incl (A:=B) (B:=alt A B) Finset.subset_union_right)) h⟩
  rintro ⟨h,k⟩
  refine Compare.trans (h.plus B) ?_
  rw [alt_comm]
  intro R _ _ f U V
  simpa only [alt_alt] using k.plus C f U V

lemma rules : Arbiter.Rules alt (Compare (S:=S)) where
  same X := (Refines.refl X).compare
  pass := Compare.trans
  put Z h := h.put Z
  cases X Y Z W := by rw [alt_mul,compare_alt]

lemma compare_one (A : Menu S) : Compare 1 A := by
  apply Refines.compare
  intro x hx
  rw [mem_one.mp hx]
  exact Gives.minimum _

end
end Ledger.Menu
