import ManyMovements
import LocalFactors
import ClosedSum

/- A residue tensor admits a price bound if some integral lift has
that bound. In particular the two ranks at the endpoints may use
incompatible lifts. -/
set_option autoImplicit false
set_option maxHeartbeats 845000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y I : Type} [Finite X] [Finite Y] {H : Book S} {p : ℕ}
    {F G : S → S → Prop} {ρ a b : ℝ} {D : Finset S} {B : Board S X} {C : Board S Y}
    {x : X → ZMod p} {y : Y → ZMod p} {z : X → ZMod p}

def Lift (H : Book S) (p : ℕ) (ρ : ℝ) (F : S → S → Prop)
    (B : Board S X) (x : X → ZMod p) (a : ℝ) :=
  ∃ t : X → ℤ, Int.cast ∘ t = x ∧ Tight H p ρ F B t a

namespace Lift

lemma mono (h : Lift H p ρ F B x a) (he : a ≤ b) : Lift H p ρ F B x b := by
  obtain ⟨t,ht,h⟩ := h
  exact ⟨t,ht,h.mono he⟩

lemma more (h : Lift H p ρ F B x a) (hr : ∀ s t, F s t → G s t) :
    Lift H p ρ G B x a := by
  obtain ⟨t,ht,h⟩ := h
  exact ⟨t,ht,h.more hr⟩

lemma zero (H : Book S) (p : ℕ) (ρ : ℝ) (F : S → S → Prop) (B : Board S X) (a : ℝ) :
    Lift H p ρ F B 0 a := ⟨0,by ext;simp,Tight.zero H p ρ F B a⟩

lemma reduce {t : X → ℤ} (h : H.val B t ≤ ↑a) :
    Lift H p ρ F B (Int.cast ∘ t) a := ⟨t,rfl,Tight.initial h⟩

lemma neg (h : Lift H p ρ F B x a) : Lift H p ρ F B (-x) a := by
  obtain ⟨t,rfl,h⟩ := h
  exact ⟨-t,by ext;simp,h.neg⟩

lemma product (h : Lift H p ρ F B x a) (k : Lift H p ρ F C y b) :
    Lift H p ρ F (B.prod C) (tmul x y) (a+b) := by
  obtain ⟨t,rfl,ht⟩ := h
  obtain ⟨u,rfl,hu⟩ := k
  exact ⟨tmul t u,by ext;simp,ht.product hu⟩

lemma power (n : ℕ) (h : Lift H p ρ F B x a) :
    Lift H p ρ F (B.pow n) (tpow x n) (n*a) := by
  obtain ⟨t,rfl,ht⟩ := h
  exact ⟨tpow t n,by ext;simp,ht.power _⟩

lemma add (h : Lift H p ρ F B x a) (k : Lift H p ρ F B z a) (hs : D.Nonempty)
    (hl : B.supp ⊆ D) (hF : Inside D F) :
    Lift H p ρ F B (x+z) (a+H.toll D) := by
  obtain ⟨t,rfl,ht⟩ := h
  obtain ⟨u,rfl,hu⟩ := k
  exact ⟨t+u,by ext;simp,ht.add hu hs hl hF⟩


lemma sum [Fintype I] {v : I → X → ZMod p} (hs : D.Nonempty) (hl : B.supp ⊆ D)
    (hF : Inside D F) (h : ∀ i, Lift H p ρ F B (v i) a) :
    Lift H p ρ F B (∑ i, v i) (a + H.width D * log (Fintype.card I)) := by
  choose t ht hv using h
  refine ⟨∑ i, t i,?_,Tight.sum hs hl hF hv⟩
  funext x
  simp [← ht]

lemma move [Fact p.Prime] (h : Lift H p ρ F B x a) (r : B.Res x C y) :
    Lift H p ρ F C y a := by
  obtain ⟨t,rfl,ht⟩ := h
  let _ := Fintype.ofFinite X
  obtain ⟨f,hf,e⟩ := (Board.res_iff ..).mp r
  obtain ⟨g,hg,rfl⟩ := hf.lift
  refine ⟨fun y => ∑ x, t x * g (x,y),?_,ht.move ((Board.res_iff ..).mpr ⟨g,hg,fun _ => rfl⟩)⟩
  ext i
  simp [e]

lemma line [NormedAddCommGroup S] (hg : Geometric H) (s t : S) (X : Type) [Finite X] :
    Lift H p ρ F (Board.wire s t X) (wire X (ZMod p)) (dist s t * log (Nat.card X)) := by
  rcases isEmpty_or_nonempty X with he|he
  · rw [show wire X (ZMod p) = 0 from Subsingleton.elim ..]
    exact zero ..
  rw [← hg.segment]
  exact ⟨wire X ℤ,by ext; simp [wire],(Plain.wire H p ρ s t X).close F⟩

end Lift


end
end Ledger
