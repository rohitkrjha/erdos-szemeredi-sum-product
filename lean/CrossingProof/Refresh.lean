import CrossingProof.RefreshExact
import CrossingProof.RefreshLimits
import CrossingProof.LocalPanel

/- Chapter 8. §8.4. Exact reset theorem with explicit upper bounds on structural vocabulary and numerical messages. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Grammar

open Function
variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}

lemma label_room {m u : ℕ} (h : m ≤ 2^u) (h4 : 4 ≤ u) : m * 16 ≤ 2^(2*u) := by
  rw [two_mul,pow_add]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide : 0 < 2) h4)

theorem reset [Finite D] {U : Kit b D} (h : Well U K w Z n)
    (hw : 4 ≤ w) (hb : b ≤ n) {e : ℕ} (sep : SepScheme n rate K)
    (hsep : Nat.card sep.alphabet ≤ (n+2)^e)
    (hc : overhead K e n Z (Nat.card D) ≤ 2^w) :
    ∃ L : CutDeck b D rate K, Nonempty (L.full.Refines U) ∧ Ready L w Z n := by
  let _ : NeZero b := ⟨U.pos.ne'⟩
  obtain ⟨send,hs,h1,h2⟩ := Socket.recode U.sock (fun r => U.heat r ≤ 0)
  have all := label_room h.card (hw.trans (Nat.le_mul_of_pos_left w (Nat.succ_pos K)))
  have low : Nat.card {s // U.heat s ≤ 0} * 8 ≤ 2^(2*w) :=
    (Nat.mul_le_mul_left _ (show 8 ≤ 16 by decide)).trans (label_room (by simpa using h.records 0) hw)
  let p : Reset U rate K w Z n := {
    well := h
    cert := PanelChecker.panel_certificate n b
    sep := sep
    send := send
    same := hs
    max_send := fun r i => (h1 r i).trans_le (by rwa [mul_left_comm])
    max_clean := fun r h i => (h2 r h.le i).trans_le low }
  exact ⟨p.deck,⟨p.refines⟩,p.ready hb hsep hc⟩

end SumProductProof.Grammar

end

