import CrossingProof.RunningSums

/- Chapter 8. §8.5. Read the total at the end of each address run. For an absent address the sum is zero. Induction from position zero proves uniqueness of the entire sequence of partial sums. -/
set_option autoImplicit false
set_option maxHeartbeats 1560000
noncomputable section
open Classical
namespace SumProductProof.Host.Cargo

open Codec
variable {s : Scale}

variable (v : Block (width s) (Letter s))

lemma after {i j : Pos (width s)} (a : Monotone v)
    (cut : Cut i (v i) (v (prev i))) (h : prev i < j) : (v (prev i)).addr ≠ (v j).addr := by
  change (prev i).val < j.val at h
  by_cases p : i.val = 0
  · have q : (prev i).val = 2^width s-1 := ite_eq_left p
    omega
  have e : (prev i).val = i.val-1 := ite_eq_right p
  intro eq
  exact cut.resolve_left p (Letter.addr_middle (a (show (prev i).val ≤ i.val by omega))
    (a (show i.val ≤ j.val by omega)) eq).symm

lemma final_sum {i} (a : Monotone v) (cut : Cut i (v i) (v (prev i))) :
    (running v (prev i)).val = ∑ j, charge (v j) (v (prev i)).addr := by
  dsimp only [running]
  apply Finset.sum_congr rfl
  intro j _
  split
  · rfl
  exact (charge_zero _ (after v a cut (not_le.mp ‹_›))).symm

lemma boundary {d : Addr s} (hit : ∃ j, d = (v j).addr) :
    ∃ i, Cut i (v i) (v (prev i)) ∧ d = (v (prev i)).addr := by
  let X := Finset.univ.filter (fun j => d = (v j).addr)
  have nonempty : X.Nonempty := by simpa [X,Finset.Nonempty] using hit
  let j := X.max' nonempty
  have mem : j ∈ X := X.max'_mem nonempty
  have e := (Finset.mem_filter.mp mem).2
  by_cases h : j.val+1 < 2^width s
  · let i : Pos (width s) := ⟨_,h⟩
    have p : prev i = j := Fin.ext (by simp [prev,i])
    refine ⟨i,?_⟩
    rw [p]
    refine ⟨Or.inr fun u => ?_,e⟩
    have z : i ≤ j := Finset.le_max' X i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.trans u.symm⟩)
    exact (Nat.not_succ_le_self _) z
  · have p : prev (0 : Pos (width s)) = j := Fin.ext (by simp [prev]; omega)
    exact ⟨0,Or.inl rfl,p.symm ▸ e⟩

lemma steps_iff (a : Monotone v) (u : Block (width s) (Acc s)) :
    (∀ j, Step j (v j,u j) (v (prev j),u (prev j))) ↔
      u = running v ∧ ∀ d, ∑ j, charge (v j) d ≤ limit d := by
  constructor
  · intro h
    have forced : u = running v := by
      funext i
      induction i using (wellFounded_lt (α:=Pos (width s))).induction with
      | _ i ih =>
        apply Subtype.ext
        rw [recurrence v a]
        refine (h i).1.trans ?_
        dsimp only
        split
        · rfl
        rename_i same
        have e : i.val ≠ 0 := fun g => same (.inl g)
        have t : (prev i).val = i.val-1 := ite_eq_right e
        rw [ih (prev i) (show (prev i).val < i.val by omega)]
    refine ⟨forced,fun d => ?_⟩
    subst u
    by_cases g : ∃ j, d = (v j).addr
    · obtain ⟨j,c,rfl⟩ := boundary v g
      rw [← final_sum v a c]
      exact (h j).2 c
    rw [Finset.sum_eq_zero (fun j _ => charge_zero _ (fun e => g ⟨j,e⟩))]
    exact limit_nonneg d
  · rintro ⟨rfl,h⟩ i
    exact ⟨recurrence v a i,fun c => (final_sum v a c).le.trans (h _)⟩

end SumProductProof.Host.Cargo

end

