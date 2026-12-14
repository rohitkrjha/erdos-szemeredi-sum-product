import LeastPrices

/- Boundedness of prices under translations and along affine intervals. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Isometric
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Nonempty I] {p q : Tariff E} {t : ℝ}

variable (h : Isometric p)
include h

lemma moving {u : ℝ → I → E} (m : ∀ x y i, u ((x+y)/2) i =
    (1/2 : ℝ) • (u x i + u y i)) (A : Menu I) (x y : ℝ) :
    p.pull (u ((x+y)/2)) A ≤ (p.pull (u x) A + p.pull (u y) A)/2 := by
  apply Tariff.menu_mid
  intro i
  rw [m]
  exact h.mid _ _

lemma translate (f : I → E) (z : E) :
    p.pull (fun i => f i + z) = p.pull f := by
  let u (t : ℝ) (i : I) := f i + t • z
  have m (x y : ℝ) (i : I) : u ((x+y)/2) i = (1/2 : ℝ) • (u x i + u y i) := by
    unfold u
    module
  have l : Limited (fun t => p.pull (u t)) ⊤ := by
    intro i j
    refine ⟨dist (f i) (f j),Eventually.of_forall fun t => ?_⟩
    rw [Tariff.pull_gap,h]
    exact (dist_add_right _ _ _).le
  ext A
  obtain ⟨c,hc⟩ := l.menu A
  have b : ∀ t, p.pull (u t) A ≤ c := by simpa using hc
  have e := bounded_line b (h.moving m A) 1 0
  simpa [u] using e

lemma interval_bound (f g : I → E) (A : Menu I) :
    ∃ c : ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      p.pull (fun i => f i + t • g i) A ≤ c := by
  let u (t : ℝ) (i : I) := f i + t • g i
  have l : Limited (fun t => p.pull (u t)) (𝓟 (Set.Icc (0:ℝ) 1)) := by
    intro i j
    refine ⟨‖f i - f j‖ + ‖g i - g j‖,?_⟩
    rw [eventually_principal]
    intro t ht
    rw [Tariff.pull_gap,h,dist_eq_norm]
    unfold u
    rw [add_sub_add_comm,← smul_sub]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) ht.2)
  obtain ⟨c,hc⟩ := l.menu A
  exact ⟨c,fun t a b => eventually_principal.mp hc t ⟨a,b⟩⟩


end
end Ledger.Isometric
