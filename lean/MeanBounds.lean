import PriceContinuity

/- A price bound valid for every row is inherited by the simultaneous means. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Bary
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S I J R : Type} {p : Tariff S} {q : Tariff R} {U : Pack I}
    {f g : I → S} {δ ε a b c : ℝ}

variable [Fintype J] [Nonempty J] {r : Tariff (J → S)} (h : Bary p J r)
include h

lemma upper [Nonempty I] (u : I → J → S) (A : Menu I)
    (e : ∀ j, p.pull (fun i => u i j) A ≤ a) : r.pull u A ≤ a := by
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<Fintype.card J)).mp
  apply (h.jensen u A).trans
  simpa [fixed] using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => e j)

lemma stationary (s : S) (v : J → S) (e : ∀ j, p.gap (v j) s ≤ a) :
    r.gap v (fixed J s) ≤ a := by
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<Fintype.card J)).mp
  apply (h.pair ..).trans
  simpa [fixed] using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => e j)

lemma width (u : I → J → S) (A : Finset I) (ha : A.Nonempty) (D : Finset S)
    (e : ∀ i ∈ A, ∀ j, u i j ∈ D) :
    (r.pull u).width A ≤ p.width D := by
  let := ha.to_subtype
  let v := fun i : ↥A => u i.val
  let T := Menu.just (Tile.diag (id : ↥A → ↥A) (Fin 2))
  have l : 0 < log 2 := Real.log_pos (by norm_num)
  rw [Tariff.width,div_le_iff₀ l,Tariff.pull_tile,Tile.diag_send]
  have k : ∀ j, p.pull (fun i => v i j) T ≤ p.width D * log 2 := by
    intro j
    let w := fun i : ↥A => v i j
    have a : Finset.univ.image w ⊆ D := by
      intro s hs
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
      exact e _ i.property _
    change (p.pull w).tile _ ≤ _
    rw [p.pull_tile,Tile.diag_send,Function.comp_id,p.diag_image,Nat.card_fin,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (p.width_mono (Finset.univ_nonempty.image _) a) l.le
  have b := h.upper v T k
  change (r.pull v).tile _ ≤ _ at b
  rw [r.pull_tile,Tile.diag_send,Function.comp_id] at b
  exact b


end
end Ledger.Bary
