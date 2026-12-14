import CrossingProof.SmallOutputs

/- Chapter 8. §8.7. A table of optional short messages. Each occupied position emits exactly one token. The length of the index set is charged even when several tokens coincide. -/
set_option autoImplicit false
set_option maxHeartbeats 1620000
noncomputable section
open Classical
namespace SumProductProof.Second

open Codec Soup
variable {s : Scale} {X Y C D I : Type} {n m : ℕ}
  {x : Codec X} {y : Codec Y} {c : Codec C} {d : Codec D}

def item (a : Option C) : Multiset C := a.elim 0 (fun u => {u})
def PacketList (s : Scale) (x : Codec X) (c : Codec C) (f : X → Multiset C) :=
  ∃ (I : Type) (_ : Fintype I) (g : I → X → Option C), Nat.card I ≤ room s 0 ∧
    (∀ i, c.option.Easy (fan s) x.src (fee s 0) (g i)) ∧ ∀ r, f r = ∑ i, item (g i r)

namespace PacketList

lemma singleton {g : X → Option C} (h : c.option.Easy (fan s) x.src (fee s 0) g) :
    PacketList s x c (fun r => item (g r)) :=
  ⟨Unit,inferInstance,fun _ => g,by rw [show Nat.card Unit = 1 by simp]; exact s.B_pos _,
    fun _ => h,by simp⟩

lemma empty : PacketList s x c (fun _ => 0) :=
  singleton (g:=fun _ => none) (.const _)

lemma one {g : X → C} (h : c.Easy (fan s) x.src (fee s 0) g) :
    PacketList s x c (fun r => {g r}) :=
  singleton (g:=fun r => some (g r)) h.some

lemma many [Finite I] (g : X → I → C) (count : Nat.card I ≤ room s 0)
    (h : ∀ i, c.Easy (fan s) x.src (fee s 0) (fun r => g r i)) :
    PacketList s x c (fun r => Multiset.tab (g r)) := by
  let t := Fintype.ofFinite I
  exact ⟨I,t,fun i r => some (g r i),count,fun i => (h i).some,fun _ => Multiset.tab_eq_sum _⟩
end PacketList

end SumProductProof.Second

end

