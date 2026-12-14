import CrossingProof.BlockLoad

/- Chapter 8. §8.3. Integrate the arc bound over the integer load levels. Each surviving pair contributes only where both endpoints clear the level. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator

open Finset
variable {V I : Type} [DecidableEq I] [Fintype V] [Fintype I] {G : Map V} {p n : V → I} {Q : ℕ} {f : I → I}

omit [DecidableEq I] in
lemma layers (a : I → ℕ) {m} (bound : ∀ i, a i ≤ m) :
    (∑ i, a i) = ∑ t ∈ range m, (univ.filter (fun i => t < a i)).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← card_filter]
  have eq : (range m).filter (fun t => t < a i) = range (a i) := by
    ext t
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp fun h => h.trans_le (bound i)
  rw [eq,card_range]

lemma Step.centers (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    ∑ i, ∑ j, (if f i = i ∧ f j = j then 64*Q*wt G p i j else 0) ≤
      6*(Q*G.cross p + Nat.card V) + 12*(m*k) := by
  let a (x : I × I) := if f x.1 = x.1 ∧ f x.2 = x.2 then 64*Q*wt G p x.1 x.2 else 0
  let b := load G p Q
  have bound (x) : a x ≤ m := by
    unfold a
    split
    next e => exact (h.light _ _ e.1 e.2).trans (hm _)
    exact Nat.zero_le _
  have count (t) : (univ.filter fun x => t < a x).card ≤
      6*(univ.filter fun i => t < b i).card + 12*k := by
    apply le_trans _ (hs p hp _)
    apply card_le_card
    rintro ⟨i,j⟩ hx
    have g := (mem_filter.mp hx).2
    dsimp only [a] at g
    split at g
    next u =>
      obtain ⟨d,hd,ne,hj⟩ := dart_of_pos (show 0 < wt G p i j from
        Nat.pos_of_ne_zero fun e => by simp [e] at g)
      have v := g.trans_le (h.light _ _ u.1 u.2)
      rw [wt_symm] at g
      have w := g.trans_le (h.light _ _ u.2 u.1)
      exact (G.mem_arcs p ..).mpr ⟨mem_filter.mpr ⟨mem_univ _,v⟩,
        mem_filter.mpr ⟨mem_univ _,w⟩,ne,d,hd,hj⟩
    omega
  have sums := sum_le_sum (s := range m) fun t _ => count t
  rw [← layers a bound,sum_add_distrib,← mul_sum,← layers b hm,sum_const,
    card_range,smul_eq_mul,Fintype.sum_prod_type] at sums
  rw [← sum_load G p Q,mul_left_comm 12 m]
  exact sums

end SumProductProof.Separator

end

