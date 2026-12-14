import UseAffordable
import DescentOfSimulation

/- Chapter 7. Return the simulated output words to the visible sites without changing their entries. Every retained letter is supplied by an option of the required length. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Dyad Filter
open scoped Pointwise
variable {S X Y I : Type} {P : Board S X} {Q : Board S Y} {H : Graded S}
    {D E : Finset (ℕ × Tile S)} {n a w m d : ℕ} {b r t s g v : ℝ}
    {x y : X → ℝ} [Finite X] [Finite Y]
variable {p c L k : ℕ} {τ ε : ℝ} {f : X → ℤ} {A C : Menu S}
variable {G : Finset (ℕ × Tile S)}

lemma first_comparison {T : Type} {i : S → T} {r : T → S} {B : Menu T}
    (e : Function.LeftInverse r i) (h : Sim (Menu.send i A) B) (q : Valid D A)
    (ht : 0 < τ) (p : ℕ) :
    ∃ E, (∀ v ∈ E, Available i B v) ∧ ∃ c, Works D E p c τ := by
  obtain ⟨F,hF,c,z⟩ := h _ (q.send i) _ ht p
  refine ⟨returns i r F,?_,c,?_⟩
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨k,t⟩ := Finset.mem_filter.mp hw
    refine ⟨(hF _ k).1,?_⟩
    change Menu.Gives (B^w.1) (Tile.send i (Tile.send r w.2))
    rw [t.restore e]
    exact (hF _ k).2
  filter_upwards [z] with n hn
  refine run_of_packs (Real.one_le_exp (by positivity)) (fun U hu => ?_)
  have w : Outputs (sent i D) n (U.send i).B (U.send i).x := outputs_pack.mpr (hu.send i)
  exact Approx.unsend (U:=U) (f:=i) (hn _ _ _ w) (fun _ hw => hw.returned e)

end Ledger.Lift

end

