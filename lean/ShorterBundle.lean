import DescentOfSimulation
import JoinWires

/- Binary wires with a distinguished additional site. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
open Menu
variable {S R T : Type} {f : S → R} {g : R → S} {n m : ℕ} {x y : Tile S}
    {u v : Tile R} {A B : Menu S} {C L : Menu R}
    {D : Finset (ℕ × Tile S)} {E : Finset (ℕ × Tile R)}

variable {a b : S} {X Y Z : Menu (Option S)}

def bit (a b : S) : Tile S := Tile.edge a b (Fin 2)
def viaA (a : S) := bit (some a) none
def viaB (b : S) := bit none (some b)

lemma bit_send (f : S → R) (a b : S) : Tile.send f (bit a b) = bit (f a) (f b) :=
  Tile.edge_send ..

lemma bit_loop (a : S) : bit a a ≤ 1 := by
  let U := Pack.line a a (Fin 2)
  have h : U.B.Pure U.rat := Board.At.pure (s:=a) (by
    intro x y e
    have k : x = y := Prod.ext (e.1 rfl) (e.2 rfl)
    rw [k])
  exact gives_just.mp (Built.pack.mp (Built.pure _ h))

lemma bit_path (a b c : S) : bit a c ≤ bit a b * bit b c := by
  apply Tile.make_le.mpr
  exact (splice a b c (Fin 2)).hom (Int.castRingHom ℚ)

lemma bit_slack (a b : S) (h : m ≤ n) : bit a b ^ m ≤ bit a b ^ n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact Tile.enlarge _ _

def foldAt (a : S) (s : Option S) := s.getD a

lemma backAt (a : S) : Function.LeftInverse (foldAt a) some := fun _ => rfl

lemma small_side {j k r : ℕ} (h : j+k = 2*r)
    (l : Tile.send some y ≤ Tile.send some x * viaA a ^ j * viaB b ^ k) :
    y ≤ x * bit a b ^ r := by
  by_cases q : k ≤ r
  · have t := Tile.send_mono (foldAt a) l
    rw [Tile.retrace (backAt a),map_mul,map_mul,map_pow,map_pow,Tile.retrace (backAt a),
      viaA,viaB,bit_send,bit_send] at t
    have s := Tile.pair_mono (Tile.pair_mono (le_refl x) (Tile.power_mono (bit_loop a) j))
      (bit_slack a b q)
    rw [one_pow,mul_one] at s
    exact t.trans s
  have t := Tile.send_mono (foldAt b) l
  rw [Tile.retrace (backAt b),map_mul,map_mul,map_pow,map_pow,Tile.retrace (backAt b),
    viaA,viaB,bit_send,bit_send] at t
  have s := Tile.pair_mono (Tile.pair_mono (le_refl x) (bit_slack a b (m:=j) (n:=r) (by omega)))
    (Tile.power_mono (bit_loop b) k)
  rw [one_pow,mul_one] at s
  exact t.trans s

end
end Ledger
