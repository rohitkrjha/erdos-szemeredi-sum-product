import PriceMeans

/- Singleton and two-point means. The latter are simultaneous exact midpoints. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Bary
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S I J R : Type} {p : Tariff S} {q : Tariff R} {n m : ℕ}
variable [Fintype J] [Nonempty S]

omit [Nonempty S] in
lemma first (p : Tariff S) (k : Fintype.card J = 1) :
    ∃ r, Bary p J r := by
  let e := (Fintype.equivFinOfCardEq k).symm
  let f := fun x : J → S => x (e 0)
  refine ⟨p.pull f,?_,?_,?_⟩
  · rw [Tariff.pull_twice]
    exact p.pull_id
  · intro x d
    have t : e 0 = d (e 0) := e.symm.injective (Subsingleton.elim _ _)
    rw [Tariff.pull_gap]
    exact (congrArg (fun i => p.gap (x (e 0)) (x i)) t.symm).trans (p.gap_self _)
  intro I _ v A
  rw [← e.sum_comp (fun j => p.pull (fun i => v i j) A),Fin.sum_univ_one,k,Nat.cast_one,
    one_mul,Tariff.pull_twice]
  exact le_rfl

lemma second (p : Tariff S) (k : Fintype.card J = 2) :
    ∃ r, Bary p J r := by
  let e := (Fintype.equivFinOfCardEq k).symm
  let l := fun x : J → S => x (e 0)
  let b := fun x : J → S => x (e 1)
  obtain ⟨r,t,m⟩ := p.many_mids l b
  refine ⟨r.pull Sum.inr,?_,?_,?_⟩
  · rw [Tariff.pull_twice,← t]
    apply Tariff.pull_eq
    intro s
    exact (m (fixed J s)).unique (r.same_mid _)
  · intro x g
    rw [Tariff.pull_gap]
    apply (m x).unique
    have a := m (x ∘ g)
    let v := e.trans (g.trans e.symm)
    have h (i : Fin 2) : g (e i) = e (v i) := by simp [v]
    have d : v 0 ≠ v 1 := v.injective.ne (by decide)
    unfold l b at a ⊢
    simp only [Function.comp_apply,h] at a
    have z : v 0 = 0 ∧ v 1 = 1 ∨ v 0 = 1 ∧ v 1 = 0 := by omega
    rcases z with ⟨f,s⟩|⟨f,s⟩ <;> rw [f,s] at a
    · exact a
    exact a.reverse
  intro I _ v A
  rw [← e.sum_comp (fun j => p.pull (fun i => v i j) A),Fin.sum_univ_two,k,Nat.cast_ofNat]
  have h := Tariff.menu_mid A (fun i => m (v i))
  rw [Tariff.pull_twice]
  rw [← t]
  simp only [Tariff.pull_twice]
  exact (le_div_iff₀' (by norm_num : (0:ℝ)<2)).mp h


end
end Ledger.Bary
