import GridLetters

/- Chapter 7. Combine a full field with the retained letters. The comparison in each extended price holds before selecting any graded summands. -/
set_option autoImplicit false
set_option maxHeartbeats 1560000
noncomputable section
open Classical
namespace Ledger.Smooth.Layout
open Real (log exp)

open Menu
open scoped Pointwise
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E} {T : Pack E}
    {S : Type} {j m A : ℕ} {l : Layout p T} {q : Tariff S}
    {i : E → S} {f : Fork p T} {b : l.Choice A}
    (o : ∀ q : Tariff S, Offer f b j i q)

lemma supply_backed {a : ℝ} (h : b.C.Limited a) :
    Backed (deals o) (send (liftSite i) (l.supply b j)) ((send i b.Y)^j)
      (l.rate A j b a) (b.k*(l.H*j)^2) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,u,hu,rfl⟩ := mem_mul.mp hy
  rw [← map_pow,just_val,Finset.mem_singleton] at hv
  subst v
  have e := (cells_shred o).mul ((tether_shred o).power (A*j))
  have d := (e.power b.k).mul
    (Shred.sent (w:=localPrices o) (μ:=(deals o).μ) (γ:=f.gamma) Sum.inl h hu)
  apply Shred.send
  refine d.mono ?_ le_rfl (by simp)
  intro q
  simp only [Pi.add_apply,Tariff.power,localPrices,recover,(o q).scale]
  change _ ≤ (o q).s * ((j:ℝ) * (q.pull i) b.Y)
  rw [mul_left_comm (o q).s]
  exact (o q).cover

end Ledger.Smooth.Layout

end

