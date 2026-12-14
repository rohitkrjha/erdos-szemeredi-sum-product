import SharedPrice

/- A two-ended diagonal is a wire, even when the ends coincide. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Menu
open scoped Pointwise
variable {S R T X Y I J : Type} {A B : Menu S} {x y : Tile S}
    {U V : Pack S} {a b c : ℝ}

variable {s t z : S}

def ports (s t : S) : Bool → S
  | false => s
  | true => t

lemma range_ports (s t : S) : Set.range (ports s t) = ↑({s,t} : Finset S) := by
  ext x
  simp [ports,eq_comm]

def Tile.edge (s t : S) (X : Type) [Finite X] [Nonempty X] : Tile S :=
  Tile.make (Pack.line s t X)

lemma Tile.edge_diag (s t : S) (X : Type) [Finite X] [Nonempty X] :
    Tile.edge s t X = Tile.diag (ports s t) X := by
  apply make_eq.mpr
  let e : X × X ≃ (Bool → X) := ⟨fun x b => if b then x.2 else x.1,
    fun w => (w false,w true),fun _ => rfl,fun w => by ext b;cases b <;>rfl⟩
  refine ⟨e,?_,?_⟩
  · intro i x y
    change ((i = s → x.1 = y.1) ∧ (i = t → x.2 = y.2)) ↔
      ∀ b, i = ports s t b → e x b = e y b
    exact ⟨fun h b => by cases b;exact h.1;exact h.2,fun h => ⟨h false,h true⟩⟩
  intro x
  have q : (∀ i j, e x i = e x j) ↔ x.1 = x.2 :=
    ⟨fun h => h false true,fun h i j => by cases i <;> cases j <;> simp [e,h]⟩
  change wire X ℤ x = shared Bool X ℤ (e x)
  simp only [shared,q,wire]

lemma Tile.edge_send (f : S → R) (s t : S) (X : Type) [Finite X] [Nonempty X] :
    Tile.send f (Tile.edge s t X) = Tile.edge (f s) (f t) X := by
  have h : f ∘ ports s t = ports (f s) (f t) := funext fun b => by cases b <;> rfl
  rw [Tile.edge_diag,Tile.edge_diag,Tile.diag_send,h]

namespace Tariff

def gap (p : Tariff S) (s t : S) := p.width {s,t}

variable (p : Tariff S)
lemma gap_pos (s t : S) : 0 ≤ p.gap s t := p.width_pos _
lemma gap_swap (s t : S) : p.gap s t = p.gap t s := by rw [gap,gap,Finset.pair_comm]

lemma edge_cost (s t : S) (X : Type) [Finite X] [Nonempty X] :
    p.tile (Tile.edge s t X) = p.gap s t * log (Nat.card X) := by
  rw [Tile.edge_diag,p.diag_width (range_ports ..)]
  rfl

lemma pull_gap (f : R → S) (s t : R) : (p.pull f).gap s t = p.gap (f s) (f t) := by
  rw [gap,p.pull_width f _ (by simp),gap]
  simp

lemma scale_gap (h : 0 ≤ c) (s t : S) : (p.scale c h).gap s t = c*p.gap s t := by
  simp only [gap,width,scale_tile,mul_div_assoc]

end Tariff

end
end Ledger
