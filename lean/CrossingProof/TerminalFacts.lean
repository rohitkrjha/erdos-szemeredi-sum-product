import CrossingProof.SecondStage

/- Chapter 8. §8.7. A nonempty balanced packet with no root contradicts the root existence property. In a full packet, one bit is sent for each terminal and there are no other bit messages. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Classical
namespace SumProductProof.Knit

open Multiset
variable {D X : Type} {b : ℕ} (L : Knit b D)

lemma empty_if_no_root {m : Multiset L.R} (h : Bal L.sock m) (r : L.roots m = 0) : m = 0 := by
  obtain ⟨V,_,f,rfl⟩ := exists_tab m
  obtain ⟨G,t⟩ := bal_tab.mp h
  by_cases e : Nonempty V
  · have p := (L.sound e _ _ t (r.le.trans (by decide))).2
    obtain ⟨v,a⟩ := (p.each ⟨0,L.pos⟩).exists
    have g : some (⟨0,L.pos⟩ : Fin b) ∈ (tab f).map L.terminal :=
      mem_map.mpr ⟨f v,mem_tab.mpr ⟨v,rfl⟩,a⟩
    exact (count_eq_zero.mp r g).elim
  apply card_eq_zero.mp
  rw [card_tab,Nat.card_eq_fintype_card,Fintype.card_eq_zero_iff]
  exact not_nonempty_iff.mp e

def sendBit (g : Fin b → Bool → X) (r : L.R) : Multiset X :=
  (L.terminal r).elim 0 fun j => {g j (L.bit r)}

lemma bit_table {m : Multiset L.R} {x : Fin b → Bool} (t : L.Valid x m)
    (g : Fin b → Bool → X) :
    Slots.total (L.sendBit g) m = tab (fun i => g i (x i)) := by
  obtain ⟨V,_,f,rfl⟩ := exists_tab m
  obtain ⟨G,u⟩ := t.exists_match rfl
  have p := (t.sound rfl u).2
  rw [Slots.total_apply,map_tab,sum_tab,tab_eq_sum]
  symm
  apply Fintype.sum_of_injective p.root p.root_injective
  · intro v h
    have a : L.terminal (f v) = none := by
      cases e : L.terminal (f v) with
      | none => rfl
      | some i => exact (h ⟨i,(p.eq_root e).symm⟩).elim
    rw [sendBit,a]
    rfl
  intro i
  have a : L.terminal (f (p.root i)) = some i := p.terminal_root i
  rw [sendBit,a,t.exposes _ (mem_tab.mpr ⟨_,rfl⟩) _ a]
  rfl

end SumProductProof.Knit

end

