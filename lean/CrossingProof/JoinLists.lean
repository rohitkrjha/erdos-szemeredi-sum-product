import CrossingProof.SmallOutputs

/- Chapter 8. §8.7. Concatenate lists on the same coordinate alphabet. Either list can be empty. A singleton assigns one amount to a fixed or computed destination. -/
set_option autoImplicit false
set_option maxHeartbeats 1620000
noncomputable section
open Classical
namespace SumProductProof.Second

open Codec Soup
variable {s : Scale} {X Y C D I : Type} {n m : ℕ}
  {x : Codec X} {y : Codec Y} {c : Codec C} {d : Codec D}

namespace Emit
lemma zero : Emit s x c 0 (fun _ => 0) := by
  refine ⟨⟨Empty,by simp,Empty.elim,Empty.elim,fun i => i.elim,fun i => i.elim,fun i => i.elim⟩,?_⟩
  intro r
  simp [Channels.net]

lemma one {f : X → C} {a : X → ℤ} (h : c.Easy (fan s) x.src (fee s n) f)
    (v : Digits (fan s) x.src (fee s n) a) (small : ∀ r, (a r).natAbs ≤ amplitude s) :
    Emit s x c n (fun r => postAt (f r) (a r)) := by
  refine ⟨⟨Unit,by rw [show Nat.card Unit = 1 by simp]; exact s.B_pos _,
    fun _ => some ∘ f,fun _ => a,fun _ => h.some,fun _ => v,fun _ => small⟩,?_⟩
  intro r
  simp [Channels.net,give]

lemma add {f g : X → C → ℤ} (a : Emit s x c n f) (b : Emit s x c m g) :
    Emit s x c (max n m+1) (fun r => f r + g r) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  refine ⟨⟨u.I ⊕ v.I,?_,Sum.elim u.dest v.dest,Sum.elim u.value v.value,?_,?_,?_⟩,?_⟩
  · rw [Nat.card_sum]
    exact (Nat.add_le_add u.count v.count).trans (room_sum s n m)
  · rintro (i|i)
    · exact (u.access i).mono (fee_le s (by omega))
    exact (v.access i).mono (fee_le s (by omega))
  · rintro (i|i)
    · exact (u.digits i).mono (fee_le s (by omega))
    exact (v.digits i).mono (fee_le s (by omega))
  · rintro (i|i)
    · exact u.bound i
    exact v.bound i
  intro r
  refine (congrArg₂ (· + ·) (hu r) (hv r)).trans ?_
  exact (Fintype.sum_sum_type (Sum.elim (fun i => give (u.dest i r) (u.value i r))
    (fun j => give (v.dest j r) (v.value j r)))).symm.trans (by
      simp only [Channels.net,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr])
end Emit

end SumProductProof.Second

end

