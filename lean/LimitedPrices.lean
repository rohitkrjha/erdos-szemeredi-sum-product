import JointGap

/- Pointwise bounds on wire lengths suffice for compactness of a family of prices. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
variable {S R T : Type} {ι : Type*} {F : Filter ι} {q : ι → Tariff S} {p : Tariff S}

def Limited (q : ι → Tariff S) (F : Filter ι) : Prop :=
  ∀ s t, ∃ c : ℝ, ∀ᶠ i in F, (q i).gap s t ≤ c

lemma Limited.cost [Nonempty S] (h : Limited q F) (W : Pack S) :
    ∃ c : ℝ, ∀ᶠ i in F, (q i).cost W ≤ c := by
  let s := Classical.arbitrary S
  let D := W.B.finite_supp.toFinset
  choose c hc using fun t => h t s
  have t : ∀ᶠ i in F, ∀ x ∈ D, (q i).gap x s ≤ c x :=
    (eventually_all_finset D).mpr (fun x _ => hc x)
  refine ⟨(∑ x ∈ D, c x)*log (Nat.card W.X),?_⟩
  filter_upwards [t] with i hi
  exact ((q i).star W s (D:=D) (by simp [D])).trans
    (mul_le_mul_of_nonneg_right (Finset.sum_le_sum hi)
      (Real.log_nonneg (by exact_mod_cast (Nat.card_pos (α:=W.X)))))

lemma Limited.menu [Nonempty S] (h : Limited q F) (A : Menu S) :
    ∃ c : ℝ, ∀ᶠ i in F, q i A ≤ c := by
  choose c hc using fun x : Tile S => h.cost x.read
  let M := A.val.sup' (nonempty A) c
  have t : ∀ᶠ i in F, ∀ x ∈ A.val, (q i).cost x.read ≤ c x :=
    (eventually_all_finset _).mpr (fun x _ => hc x)
  refine ⟨M,?_⟩
  filter_upwards [t] with i hi
  apply (q i).upper
  intro x hx
  have e := hi x hx
  rw [Tariff.cost,Tile.make_read] at e
  exact e.trans (Finset.le_sup' c hx)

def Approaches (q : ι → Tariff S) (F : Filter ι) (p : Tariff S) :=
  ∀ A : Menu S, Tendsto (fun i => q i A) F (𝓝 (p A))

lemma limit_tariff [F.NeBot] (r : Menu S → ℝ)
    (h : ∀ A : Menu S, Tendsto (fun i => q i A) F (𝓝 (r A))) :
    ∃ p, Approaches q F p := by
  refine ⟨⟨r,fun A => ?_,fun {A B} k => ?_,fun A B => ?_,fun A B => ?_⟩,h⟩
  · exact ge_of_tendsto (h A) (Eventually.of_forall fun i => (q i).positive A)
  · exact le_of_tendsto_of_tendsto (h A) (h B) (Eventually.of_forall fun i => (q i).order k)
  · exact tendsto_nhds_unique (h _) (((h A).add (h B)).congr'
      (Eventually.of_forall fun i => ((q i).times ..).symm))
  exact tendsto_nhds_unique (h _) (((h A).max (h B)).congr'
    (Eventually.of_forall fun i => ((q i).either ..).symm))

end
end Ledger
