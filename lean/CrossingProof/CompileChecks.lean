import CrossingProof.HeaderTest

/- Chapter 8. §8.3. A unique solution of the equations on parts induces exactly one solution of the verification equations on vertices. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator.Block

open Function Finset
variable {M B : ℕ} {V A : Type} {G : Map V} {n p : V → Fin M}

variable [Fintype V] {T : Type} {S : SumScheme M B} {R : System M B A T} {c : V → Label S A T}

lemma Valid.solution (a : Valid S R G n p c) (hn : Injective n) (hp : Led G n p)
    (any : ∃ h, Solution R G p h) :
    ∃ h, Solution R G p h ∧ (fun v => (c v).1) = h ∘ p := by
  obtain ⟨base,ok⟩ := any
  let h (i : Fin M) := if g : ∃ v, p v = i then (c g.choose).1 else base i
  have eq v : (c v).1 = h (p v) := by
    have g : ∃ x, p x = p v := ⟨v,rfl⟩
    unfold h
    rw [dite_eq_left g]
    exact a.agree hp g.choose_spec.symm
  have func : (fun v => (c v).1) = h ∘ p := funext eq
  refine ⟨h,fun i => ?_,func⟩
  by_cases g : ∃ v, p v = i
  · obtain ⟨v,rfl⟩ := g
    have ts : (fun t => S.total ((c v).2 t)) = tot R G p (fun v => (c v).1) (p v) :=
      funext fun t => total S hn hp _ (a.chk t) v
    rw [← eq v,← func,← ts]
    exact (a v).2.2
  have z : tot R G p (h ∘ p) i = tot R G p (base ∘ p) i := by
    funext t
    simp [tot,not_exists.mp g]
  rw [z,show h i = base i from dite_eq_right g]
  exact ok _

lemma compile (S : SumScheme M B) (hn : Injective n) (hp : Led G n p)
    (unique : ∃! h, Solution R G p h) : ∃! c, Valid S R G n p c := by
  obtain ⟨h,ok⟩ := unique.exists
  choose labels pass force using fun t =>
    chk S hn hp (pay R G p (h ∘ p) t) (fun _ => R.bound ..)
  let c v := (h (p v),fun t => labels t v)
  refine ⟨c,fun v => ⟨fun _ e => congrArg h e.symm,fun t => pass t v,?_⟩,?_⟩
  · have eq : (fun t => S.total (labels t v)) = tot R G p (h ∘ p) (p v) :=
      funext fun t => total S hn hp _ (pass t) v
    exact eq.symm ▸ ok _
  intro b hb
  obtain ⟨h',yes,eq⟩ := hb.solution hn hp unique.exists
  obtain rfl := unique.unique ok yes
  funext v
  refine Prod.ext (congrFun eq v) (funext fun t => ?_)
  have g := hb.chk t
  rw [eq] at g
  exact congrFun (force t _ g) v

end SumProductProof.Separator.Block

end

