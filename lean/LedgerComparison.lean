import VisibleErrors
import ResidueBounds
import ExceptionalPrimes

/- Transfer through a residue field. The price of a chosen lift can
be used at both endpoints of a movement even if the residue ranks
were certified using different lifts. -/
set_option autoImplicit false
set_option maxHeartbeats 825000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y : Type} [Finite X] [Finite Y] {H : Book S} {p e n : ℕ}
    {B L R M : Board S X} {D A : Finset S} {F G : S → S → Prop}
    {W a b : ℝ} {x : X → ZMod p} {t : X → ℤ}

lemma Lift.change (h : Lift H p (temp W e) F B (Int.cast ∘ t) a)
    (hs : A.Nonempty) (hl : B.supp ⊆ A) (hF : Inside A F) (hw : H.width A ≤ W)
    (hn : Nat.card X ≤ p^e) (ha : 0 ≤ a) :
    Tight H p (temp W e) F B t (a + H.toll A) := by
  obtain ⟨u,he,hu⟩ := h
  have hd (i : X) : (p:ℤ) ∣ (t-u) i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Pi.sub_apply,Int.cast_sub, sub_eq_zero]
    exact (congrFun he i).symm
  obtain ⟨z,hz⟩ := div_scalar hd
  have hi : Plain H p (temp W e) B (t-u) a := hz.symm ▸ (Plain.divisible p hs hl hw hn z).mono ha
  simpa only [sub_add_cancel] using (hi.close F).add hu hs hl hF

variable [NormedAddCommGroup S] [NormedSpace ℝ S]

lemma Lift.midpoint (hg : Geometric H) (w : Walk D n L R M)
    (hx : Lift H p (temp W e) (withinSet D) L x a)
    (hy : Lift H p (temp W e) F R x b)
    (hi : ∀ s t, F s t → withinSet D s t)
    (hs : A.Nonempty) (hl : R.supp ⊆ A) (hF : Inside A F) (hw : H.width A ≤ W)
    (hn : Nat.card X ≤ p^e) (hb : 0 ≤ b) :
    Lift H p (temp W e) (withinSet D) M x ((a+b+H.toll A)/2) := by
  obtain ⟨t,rfl,ht⟩ := hx
  rw [add_assoc]
  exact ⟨t,rfl,hg.midway _ _ _ _ w ht ((hy.change hs hl hF hw hn hb).more hi)⟩


omit [NormedSpace ℝ S] in
lemma Lift.target [Nonempty Y] {s r : S} (hg : Geometric H)
    (hc : ∀ u : ℝ, Tight H p (temp W e) (withinSet D) B t u → H.real B t ≤ u+1)
    (h : Lift H p (temp W e) (withinSet D) (B.prod (Board.wire s r Y))
      (tmul (Int.cast ∘ t) (wire Y (ZMod p))) a)
    (hl : B.supp ⊆ D) (hs : s ∈ D) (hr : r ∈ D) (hw : H.width D ≤ W)
    (hn : Nat.card X * Nat.card Y ^ 2 ≤ p^e) (ha : 0 ≤ a) :
    H.real B t + dist s r * log (Nat.card Y) ≤ a + H.toll D + 1 := by
  have eq : (Int.cast ∘ tmul t (wire Y ℤ) : X × Y × Y → ZMod p) =
      tmul (Int.cast ∘ t) (wire Y (ZMod p)) := by ext; simp [wire]
  rw [← eq] at h
  have hk := h.change ⟨s,hs⟩ ((withinSet.inside D).extra hl ⟨hs,hr⟩ Y) (withinSet.inside D)
    hw (by simpa only [Nat.card_prod,sq] using hn) ha
  have hq := hc (a+H.toll D-H.cost s r Y) (Tight.drop ⟨hs,hr⟩ Y
    (hk.mono (le_of_eq (by ring))))
  rw [hg.segment] at hq
  linarith only [hq]


end
end Ledger
