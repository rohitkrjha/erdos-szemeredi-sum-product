import Interchange

/- At a nonzero entry, successive exchanges recover every local
factor. In particular a separable weight over the prime field has
an integral separable lift. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
namespace Ledger.Board
noncomputable section
open Classical
open Real (log exp)

variable {S X K : Type} {B : Board S X} {u : X → K}

lemma replace_eq {x y : X} {s : S} (h : B.rel s x y) : B.replace s x y = x := by
  apply B.detect
  intro t
  by_cases e : t = s
  · subst t; exact B.trans (B.part ..) (B.symm h)
  exact B.rest e ..

lemma get_eq (B : Board S X) (s : S) (z : X) :
    B.At s (fun x => B.replace s z x) := by
  intro x y h
  apply B.detect
  intro t
  by_cases e : t = s
  · subst t
    exact B.trans (B.part ..) (B.trans h (B.symm (B.part ..)))
  exact B.trans (B.rest e ..) (B.symm (B.rest e ..))

lemma Pure.pieces [Field K] (h : B.Pure u) {z : X} (hz : u z ≠ 0)
    (D : Finset S) (x : X) (hd : ∀ t, t ∉ D → B.rel t x z) :
    u x = u z * ∏ s ∈ D, (u (B.replace s z x) / u z) := by
  induction D using Finset.induction_on generalizing x with
  | empty =>
    have e := B.detect (x:=x) (y:=z) (fun s => hd s (Finset.notMem_empty _))
    simp [e]
  | @insert s D hs ih =>
    have hD (t : S) (ht : t ∉ D) : B.rel t (B.replace s x z) z := by
      by_cases he : t = s
      · subst t; exact B.part ..
      exact B.trans (B.rest he ..) (hd t (by simp [he,ht]))
    have hx := ih (B.replace s x z) hD
    have eq : (∏ t ∈ D, (u (B.replace t z (B.replace s x z)) / u z)) =
        ∏ t ∈ D, (u (B.replace t z x) / u z) :=
      Finset.prod_congr rfl fun t ht =>
        congrArg (fun a => u a / u z) (B.get_eq t z _ _ (B.rest (fun e : t = s => hs (e ▸ ht)) x z))
    rw [eq] at hx
    rw [Finset.prod_insert hs,mul_left_comm,← hx,div_mul_eq_mul_div,eq_div_iff hz]
    exact (h s x z).trans (mul_comm ..)

theorem Pure.factors [Field K] (h : B.Pure u) :
    ∃ (D : Finset S) (c : K) (v : S → X → K),
      (∀ s, B.At s (v s)) ∧ ∀ x, u x = c * ∏ s ∈ D, v s x := by
  by_cases hu : u = 0
  · exact ⟨∅,0,fun _ _ => 1,fun _ _ _ _ => rfl,fun _ => by simp [hu]⟩
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hu
  obtain ⟨D,hD⟩ := B.bounded
  refine ⟨D,u z,fun s x => u (B.replace s z x) / u z,?_,fun x =>
    h.pieces hz D x (fun t ht => hD t ht _ _)⟩
  intro s x y he
  exact congrArg (fun a => u a / u z) (B.get_eq s z _ _ he)

theorem Pure.lift {p : ℕ} [Fact p.Prime] {w : X → ZMod p} (h : B.Pure w) :
    ∃ t : X → ℤ, B.Pure t ∧ Int.cast ∘ t = w := by
  obtain ⟨D,c,v,hv,he⟩ := h.factors
  refine ⟨fun x => (c.val:ℤ) * ∏ s ∈ D, ((v s x).val:ℤ),?_,?_⟩
  · refine (B.pure_const _).mul <| Pure.prod (f:=fun s x => ((v s x).val:ℤ)) ?_
    intro s _
    exact At.pure (s:=s) (fun x y eq => by rw [hv s _ _ eq])
  funext x
  simpa only [Function.comp_apply,Int.cast_mul,Int.cast_prod,Int.cast_natCast,
    ZMod.natCast_zmod_val] using (he x).symm

end
end Ledger.Board
