import CrossingProof.AxisFlip

/- Chapter 8. §8.5. If a layer switches the processor bit, use exactly the corresponding neighbor. Switching a seat bit stays on the processor. Routing depends on the layer and the slot alone. -/
set_option autoImplicit false
set_option maxHeartbeats 1560000
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable {s : Scale}

open Bitonic
variable {h : ℕ}

abbrev Dir (s : Scale) := Option (Fin s.L)
def look (p : s.pid) (d : Dir s) := d.elim p (s.neighbor p)
@[simp] lemma look_none (p : s.pid) : look p none = p := rfl
abbrev star {α : Type} (v : s.pid → α) (p : s.pid) := v ∘ look p

lemma site_neighbor (p : s.pid) (j : Fin s.L) :
    site s (s.neighbor p j) = flip j (site s p) := by
  apply pos_ext
  intro t ht
  rw [flip_bit,site_bit _ _ ht,site_bit _ _ ht]
  rcases j with ⟨j,u⟩
  by_cases e : j = t
  · subst j
    simp [Scale.neighbor]
  simp [Scale.neighbor,e,Ne.symm e,Fin.ext_iff]

def partner (s : Scale) (h : ℕ) (j : Fin (s.L+h)) (i : Pos h) : Dir s × Pos h :=
  if q : j.val < h then (none,flip ⟨j,q⟩ i)
  else (some ⟨j.val-h,by omega⟩,i)

lemma flip_slot (p : s.pid) (i : Pos h) (j : Fin (s.L+h)) :
    flip j (slot s h (p,i)) =
      slot s h (look p (partner s h j i).1,(partner s h j i).2) := by
  apply pos_ext
  intro t ht
  rw [flip_bit,slot_val,slot_val,Nat.testBit_two_pow_mul_add _ i.isLt,
    Nat.testBit_two_pow_mul_add _ (partner s h j i).2.isLt]
  by_cases r : j.val < h
  · simp only [partner,r,↓reduceDIte,look_none,flip_bit]
    by_cases u : t < h
    · rw [ite_eq_left u,ite_eq_left u]
    · simp [u,show j.val ≠ t by omega]
  · simp only [partner,r,↓reduceDIte,look,Option.elim_some,site_neighbor,flip_bit]
    by_cases u : t < h
    · simp [u,show j.val ≠ t by omega]
    · simp [u,show j.val-h = t-h ↔ j.val = t by omega]

end SumProductProof.Host

end

