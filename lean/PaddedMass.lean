import DirectionMass
import WireAddition

/- A simultaneous estimate over any finite family of primes. Neither
the number nor the sizes of outstanding wires enter the final constant. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X : Type} [NormedAddCommGroup S] [Finite X] {H : Book S}
    {B : Board S X} {x : X → ℤ} {ρ u g a : ℝ} {P : Finset ℕ} {p : ℕ}

omit [NormedAddCommGroup S] in
lemma Ride.no_wires {R : S → S → Prop} (h : Ride H p ρ R B x a)
    (hR : ∀ s t, ¬ R s t) : Plain H p ρ B x a := by
  cases h with
  | plain h => exact h
  | drop r _ _ => exact (hR _ _ r).elim

variable [NormedSpace ℝ S]

lemma Tested.directions (t : Tested H) (hg : Geometric H) (hp : ∀ p ∈ P, p.Prime)
    (hr : 0 < ρ) (D : Finset S) : Mass H ρ P D := by
  induction D using Finset.induction_on with
  | empty =>
    intro T u g hu ha he h
    let C := insert (0:S) T.B.finite_supp.toFinset
    have hs : T.B.supp ⊆ C := fun s e => Finset.mem_insert_of_mem
      (T.B.finite_supp.mem_toFinset.mpr e)
    exact t.mass (B:=T.B) hp hr T.live ha hu (Finset.insert_nonempty _ _) hs he
      (fun p h' => (h p h').no_wires (by simp [directed]))
  | insert d _ _ ih => exact ih.insert hg d

lemma Tested.pad_bound (t : Tested H) (hg : Geometric H) (hp : ∀ p ∈ P, p.Prime)
    (hr : 0 < ρ) (hx : x ≠ 0) (hu : 0 ≤ u) (ha : Arch x u) (he : 0 < g)
    {A : Finset S} {R : S → S → Prop} (hR : Inside A R)
    (q : ∀ p ∈ P, Ride H p ρ R B x (H.real B x - g)) :
    (P.card:ℝ)*g ≤ 8*ρ*u := by
  let D := (A ×ˢ A).image fun z => z.2-z.1
  apply t.directions hg hp hr D ⟨X,B,x,hx⟩ u g hu ha he
  intro p h
  exact (q p h).more fun s r e =>
    Finset.mem_image.mpr ⟨(s,r),Finset.mem_product.mpr (hR s r e),rfl⟩


end
end Ledger
