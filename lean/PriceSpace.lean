import OneUnitLoss

/- Compactness on the full product of price coordinates. No enumeration is chosen. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Arbiter
noncomputable section
open Classical
open Real (log exp)

variable {A : Type*} [CommMonoid A] {J : A → A → A} {r : A → A → Prop}
    {a b x y u v : A}

def spectrum (J : A → A → A) (r : A → A → Prop) (u : A) :=
  {p | RealRule J r u p}

lemma closed_all {X I : Type*} [TopologicalSpace X] (P : X → I → Prop)
    (h : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∀ i, P x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

theorem closed_spectrum (J : A → A → A) (r : A → A → Prop) (u : A) :
    IsClosed (spectrum J r u) := by
  have ev (x : A) : Continuous (fun p : A → ℝ => p x) := continuous_apply x
  have h : spectrum J r u = {p : A → ℝ | p u = 1} ∩
      {p | ∀ x, 0 ≤ p x} ∩ {p | ∀ x y, r x y → p x ≤ p y} ∩
      {p | ∀ x y, p (x*y) = p x + p y} ∩ {p | ∀ x y, p (J x y) = max (p x) (p y)} := by
    ext p
    exact ⟨fun q => ⟨⟨⟨⟨q.unit,q.positive⟩,fun _ _ => q.order⟩,q.times⟩,q.either⟩,
      fun ⟨⟨⟨⟨l,g⟩,d⟩,t⟩,f⟩ => ⟨l,g,fun {x y} => d x y,t,f⟩⟩
  rw [h]
  refine ((((isClosed_eq (ev u) continuous_const).inter
    (closed_all _ fun x => isClosed_le continuous_const (ev x))).inter
      (closed_all _ fun x => closed_all _ fun y => ?_)).inter
        (closed_all _ fun x => closed_all _ fun y =>
          isClosed_eq (ev _) ((ev x).add (ev y)))).inter
        (closed_all _ fun x => closed_all _ fun y =>
          isClosed_eq (ev _) ((ev x).max (ev y)))
  by_cases k : r x y
  · simpa only [k,true_implies] using isClosed_le (ev x) (ev y)
  simp [k]

theorem compact_spectrum (J : A → A → A) (e : UnitRules r u) :
    IsCompact (spectrum J r u) := by
  choose b hb using e.cap
  have h := isCompact_univ_pi (fun x => isCompact_Icc (a:=(0:ℝ)) (b:=(b x:ℝ)))
  refine h.of_isClosed_subset (closed_spectrum ..) ?_
  intro p hp
  change RealRule J r u p at hp
  exact Set.mem_pi.mpr (fun x _ => ⟨hp.positive x,hp.cap (hb x)⟩)


end
end Arbiter
