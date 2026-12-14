import CrossingProof.Ports

/- Chapter 8. §8.2. The signed table and its elementary bounds. Opposite directions use swapped payloads. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof

structure LocalRule where
  state : Type
  [finite : Finite state]
  msg : state → Port → ℕ × ℕ
  wt : state → ℤ

attribute [instance] LocalRule.finite

variable {V I : Type} {r : V → LocalRule} {w w' : ℕ}

namespace LocalRule

structure Small (u : LocalRule) (w : ℕ) : Prop where
  card : Nat.card u.state ≤ 2^w
  fst : ∀ x p, (u.msg x p).1 < 2^w
  snd : ∀ x p, (u.msg x p).2 < 2^w
  wt : ∀ x, |u.wt x| ≤ 1

theorem Small.mono {u : LocalRule} (h : u.Small w) (e : w ≤ w') : u.Small w' := by
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) e
  exact ⟨h.card.trans a,fun x i => (h.fst x i).trans_le a,fun x i => (h.snd x i).trans_le a,h.wt⟩

def messages (r : V → LocalRule) (s : ∀ v, (r v).state) (d : Dart V) :=
  (r d.1).msg (s d.1) d.2

theorem card_states [Finite V] (h : ∀ v, (r v).Small w) :
    Nat.card (∀ v, (r v).state) ≤ 2^(w * Nat.card V) := by
  let _ := Fintype.ofFinite V
  rw [Nat.card_pi,pow_mul]
  calc
    _ ≤ ∏ _ : V, (2:ℕ)^w := Finset.prod_le_prod fun v _ => (h v).card
    _ = _ := by simp [Nat.card_eq_fintype_card]

theorem abs_prod_wt [Fintype V] (h : ∀ v, (r v).Small w) (s : ∀ v, (r v).state) :
    |∏ v, (r v).wt (s v)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun v _ => (h v).wt _)

end LocalRule

namespace Map

variable (G : Map V) (r : V → LocalRule) (leg : I → Dart V) (x : I → ℕ × ℕ)

structure Matched (m : Dart V → ℕ × ℕ) : Prop where
  flip : ∀ d, d ∉ Set.range leg → m (G.flip d) = (m d).swap
  leg : ∀ i, m (leg i) = x i

def partition : ℤ := ∑ᶠ s : ∀ v, (r v).state,
  if G.Matched leg x (LocalRule.messages r s) then ∏ᶠ v, (r v).wt (s v) else 0

theorem partition_eq [Fintype V] [Fintype (∀ v, (r v).state)] :
    G.partition r leg x = ∑ s : ∀ v, (r v).state,
      if G.Matched leg x (LocalRule.messages r s) then ∏ v, (r v).wt (s v) else 0 := by
  simp only [partition,finsum_eq_sum_of_fintype,finprod_eq_prod_of_fintype]

theorem abs_partition_le [Finite V] (h : ∀ v, (r v).Small w) :
    |G.partition r leg x| ≤ 2^(w * Nat.card V) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (∀ v, (r v).state)
  rw [partition_eq]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (Finset.sum_le_card_nsmul _ _ 1 ?_) ?_
  · intro s _
    split
    · exact LocalRule.abs_prod_wt h s
    simp
  rw [Finset.card_univ,nsmul_eq_mul,mul_one,Fintype.card_eq_nat_card]
  exact_mod_cast LocalRule.card_states h

end Map

end SumProductProof

end

