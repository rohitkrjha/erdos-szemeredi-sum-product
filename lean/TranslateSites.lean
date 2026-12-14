import WireAllowance

/- Only translation and the costs of wires enter the removal of
auxiliary factors. Displacements are directed. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y : Type} [NormedAddCommGroup S] {B : Board S X} {C : Board S Y}

def Board.shift (B : Board S X) (d : S) : Board S X where
  rel s := B.rel (s-d)
  laws s := B.laws (s-d)
  detect h := B.detect fun s => by simpa using h (s+d)
  choose x u := by
    obtain ⟨y,h⟩ := B.choose x (fun s => u (s+d))
    exact ⟨y,fun s => by simpa using h (s-d)⟩
  bounded := by
    obtain ⟨D,hD⟩ := B.bounded
    exact ⟨D.image (· + d),fun s hs => hD _ (fun h =>
      hs (Finset.mem_image.mpr ⟨s-d,h,sub_add_cancel ..⟩))⟩

@[simp] lemma Board.shift_prod (B : Board S X) (C : Board S Y) (d : S) :
    (B.prod C).shift d = (B.shift d).prod (C.shift d) := rfl

@[simp] lemma Board.shift_wire (s t d : S) (X : Type) :
    (Board.wire s t X).shift d = Board.wire (s+d) (t+d) X := by
  apply Board.ext
  intro i x y
  simp [Board.wire,Board.shift,sub_eq_iff_eq_add]

lemma Board.shift_pow (B : Board S X) (d : S) (n : ℕ) :
    (B.pow n).shift d = (B.shift d).pow n := rfl

structure Geometric (H : Book S) : Prop where
  invariant {X : Type} [Finite X] (B : Board S X) (x : X → ℤ) (d : S) :
    H.val (B.shift d) x = H.val B x
  segment (s t : S) (J : Type) [Finite J] [Nonempty J] :
    H.cost s t J = dist s t * log (Nat.card J)

variable [Finite X] {x : X → ℤ} {H : Book S} {p : ℕ} {ρ a : ℝ}

lemma Geometric.unit_cost (hg : Geometric H) (s t d : S) (J : Type) [Finite J] :
    H.cost (s+d) (t+d) J = H.cost s t J := by
  unfold Book.cost Book.real
  rw [← Board.shift_wire,hg.invariant]

lemma Geometric.real (hg : Geometric H) (B : Board S X) (x : X → ℤ) (d : S) :
    H.real (B.shift d) x = H.real B x := by rw [Book.real,hg.invariant,Book.real]

lemma Plain.shift_sites (h : Plain H p ρ B x a) (hg : Geometric H) (d : S) :
    Plain H p ρ (B.shift d) x a := by
  intro ε he
  filter_upwards [h ε he] with n hn
  obtain ⟨s,hx,hc,hs⟩ := hn
  rw [← Board.shift_pow]
  exact ⟨s,hx,hc,fun i => by rw [hg.invariant]; exact hs i⟩

def directed (D : Finset S) (s t : S) := t-s ∈ D
lemma Ride.shift_sites {D : Finset S} (h : Ride H p ρ (directed D) B x a)
    (hg : Geometric H) (d : S) : Ride H p ρ (directed D) (B.shift d) x a := by
  induction h with
  | plain h => exact .plain (h.shift_sites hg d)
  | @drop _ _ _ _ _ s t hr J _ _ _ ih =>
    have h' : directed D (s+d) (t+d) := by simpa [directed] using hr
    apply Ride.drop h' J
    rw [Board.shift_prod,Board.shift_wire] at ih
    rw [hg.unit_cost]
    exact ih


end
end Ledger
