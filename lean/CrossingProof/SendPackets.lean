import CrossingProof.Recipients
import CrossingProof.TwinColumns
import CrossingProof.OutputTags

/- Chapter 8. §8.7. Each occupied output slot addresses two coordinates with a sign bit. Vacant slots contribute zero to both. -/
set_option autoImplicit false
set_option maxHeartbeats 1620000
noncomputable section
open Classical
namespace SumProductProof.Second

open Codec Soup
variable {s : Scale} {X Y C D I : Type} {n m : ℕ}
  {x : Codec X} {y : Codec Y} {c : Codec C} {d : Codec D}

open Columns

lemma flag_tag {a : X → Option C} (h : c.option.Easy (fan s) x.src (fee s 0) a) (b : Bool) :
    (bool.prod c).option.Easy (fan s) x.src (fee s 0) (fun r => (a r).map (b,·)) := by
  rintro (_|(_|i))
  · exact h.isSome.congr (fun r => by dsimp only; cases a r <;> rfl)
  · cases b
    · exact (Bit.const false).congr (fun r => by dsimp only; cases a r <;> rfl)
    exact h.isSome.congr (fun r => by dsimp only; cases a r <;> rfl)
  exact (h (.inr i)).congr (fun r => by dsimp only; cases a r <;> rfl)

def polarity (b rev : Bool) : ℤ := if b = rev then -1 else 1

lemma flag_sum (u : Option C) (rev : Bool) :
    (∑ b, give (u.map (b,·)) (polarity b rev)) =
      if rev then -send C (item u) else send C (item u) := by
  funext j
  cases rev <;> cases u <;>
    simp [item,give,polarity,send,twin,First.pairCharge,postAt]
  <;> split_ifs <;> norm_num

lemma PacketList.signed {f : X → Multiset C} (a : PacketList s x c f) (rev : Bool) :
    Emit s x (bool.prod c) 1 (fun r => if rev then -send C (f r) else send C (f r)) := by
  obtain ⟨I,fi,g,count,cheap,eq⟩ := a
  refine ⟨⟨I × Bool,?_,fun i r => (g i.1 r).map (i.2,·),fun i _ => polarity i.2 rev,
    fun i => (flag_tag (cheap i.1) i.2).mono (fee_le s (by decide)),
    fun i => .const _,?_⟩,?_⟩
  · rw [Nat.card_prod,show Nat.card Bool = 2 by simp]
    exact Scale.Bprod count s.two_B
  · intro i _
    unfold polarity
    split <;> exact Nat.one_le_pow _ _ (by decide)
  intro r
  change _ = ∑ i : I × Bool, give ((g i.1 r).map (i.2,·)) (polarity i.2 rev)
  simp only [Fintype.sum_prod_type,eq,map_sum]
  cases rev <;> simp only [flag_sum,ite_true,Bool.false_eq_true,ite_false,Finset.sum_neg_distrib]

end SumProductProof.Second

end

