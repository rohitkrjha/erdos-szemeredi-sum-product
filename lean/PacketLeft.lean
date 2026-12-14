import PacketWitness
import RationalInverses

/- No additional rank hypothesis is imposed on the integral probes. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
namespace PacketLeft
noncomputable section
open Classical Finset RationalInverses DecodingMatrices

variable {I J D U W X Y L : Type} [Fintype J]
    [Fintype D] [Fintype U] [DecidableEq W] {p r v k l a : ℕ}
    [Fact p.Prime] {β : ℝ}
    {S : I → L → Matrix U W ℤ} {q : L} {A : I → J → Matrix D D ℤ}
    {x : D → X} {y : D → Y}
    (w : PacketWitness.Witness I J L X Y p S q A x y a k l r v β)

include w in
lemma independent [Fintype W] [Nonempty Y] (hβ : 0 ≤ β) (i : I) :
    ∃ L : Matrix W U ℚ, L * (S i q).map (Int.cast : ℤ → ℚ) = 1 := by
  let y₀ (j : J) : Y := Classical.ofNonempty
  obtain ⟨D,hD⟩ := w.reads i y₀
  let P := fun j => w.G i j (y₀ j)
  have hb : ((∅ : Finset J).card:ℝ) ≤ β*Fintype.card J := by
    simp only [card_empty,Nat.cast_zero]; positivity
  have h := (hD i P ∅ hb (fun _ _ => rfl)).2 rfl
  let b : J → w.B := fun _ => Classical.ofNonempty
  let Q := together (fun j => w.π * P j)
  have he : Q b b = 1 := by
    refine prod_eq_one (f:=fun j => (w.π * P j) (b j) (b j)) fun j _ => ?_
    simp [P,w.post]
  obtain ⟨Z,hZ⟩ := column _ _ _ b Q h he
  exact transfer (S i q) (D:=Z) hZ

end
end PacketLeft
