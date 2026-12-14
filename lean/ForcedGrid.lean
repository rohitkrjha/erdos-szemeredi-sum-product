import TraceTransfer
import GridMargins

/- Chapter 7. The enlarged supply works in every visible context and for every requested accuracy. Fix the price comparison before choosing the mesh size. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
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

lemma input_order (hp : Least p) (ha : l.Rate ≤ A*l.margin) (b : l.Choice A)
    (hj : 0 < j) (i : E → S) :
    Compare (send Sum.inl ((send i b.D)^j)) (send (liftSite i) (l.supply b j)) := by
  have t : Compare (send (liftSite i) (send Sum.inl (b.D^j)))
      (send (liftSite i) (l.supply b j)) :=
    Compare.send (l.comparison hp ha b hj) (liftSite i)
  rw [send_send] at t
  rw [← map_pow,send_send]
  intro R _ _ u X Y
  exact t u X Y

lemma forcing (h : TraceTransfer) (hp : Least p) (hf : f.probes ⊆ l.d.tests)
    (ha : l.Rate ≤ A*l.margin) (b : l.Choice A) : Compare b.D b.Y := by
  intro S _ _ i U V
  apply Sim.of_batches
  intro D hD ε hε a
  obtain ⟨d,hd⟩ := hD.dim_bound
  obtain ⟨k,hk,cost⟩ := extra_cost (send i b.Y) U V (half_pos hε)
  obtain ⟨c,_,hc⟩ := limit_exists b.C
  obtain ⟨u,hu,hU⟩ := limit_exists U
  obtain ⟨v,_,hV⟩ := limit_exists V
  have hU' : U.Limited (max u v) := fun x hx => (hU x hx).mono (le_max_left ..)
  have hV' : V.Limited (max u v) := fun x hx => (hV x hx).mono (le_max_right ..)
  obtain ⟨j,m,hj,hm,rfl,hw,hr,hg⟩ :=
    room b k (32*(a+d+2)) c (max u v) (hu.trans (le_max_left ..))
  let offers := fun q : Tariff S => (supply_offer hp hf hm b i q).some
  have e := (supply_backed offers hc).extra_run (k:=k) hU' hV' hr
  have t := Compare.everywhere (extra_compare (k:=k) (input_order hp ha b hj i) (U:=U) (V:=V))
  have back : Function.LeftInverse (Sum.elim id (fun _ : Grid => i 0)) Sum.inl := fun _ => rfl
  exact h.batch (deals offers) back hD hd (group_raise _ _ _ _) t
    (e.weaken (fun _ => le_rfl) hg le_rfl) (cost _) (Nat.mul_pos hj hk) hε hw

end Ledger.Smooth.Layout

end

