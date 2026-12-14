import LatticeModels

/- Stability of the finite certificate under rounding all the input points. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}

lemma small (c t : ℝ) (ht : 0 < t) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ c*ε ≤ t := by
  let ε := min 1 (t/(|c|+1))
  have g : 0 < ε := by unfold ε; positivity
  have f : ε ≤ t/(|c|+1) := min_le_right _ _
  have b := (le_div_iff₀ (by positivity : 0 < |c|+1)).mp f
  refine ⟨ε,g,min_le_left _ _,?_⟩
  linarith only [b,mul_le_mul_of_nonneg_right (le_abs_self c) g.le,g]

omit [NormedSpace ℝ E] in
lemma rounded_tests (hp : Least p) (he : Fine E) (T : Pack E) (U : Finset (Pack E)) :
    ∃ (F : Grid →+ E) (v : E → Grid) (D : Finset (Pack E)) (L : Finset (E × E)) (δ A : ℝ),
    0 < δ ∧ 0 ≤ A ∧ U ⊆ D ∧
    (∀ W ∈ D, (p.pull (F ∘ v)).cost W + δ ≤ p.cost W + 1) ∧
    ∀ q : Tariff E, (∀ W ∈ D, q.cost W ≤ (p.pull (F ∘ v)).cost W + δ) →
      p.cost T ≤ q.cost T + 1 +
       A * ∑ a ∈ L, (dist (F (v a.1)) (F (v a.2)) - q.gap a.1 a.2) := by
  obtain ⟨D,L,d,A,hd,hA,test⟩ := hp.deficits T (by norm_num : (0:ℝ)<1/2)
  let W := D ∪ U
  let c := ∑ V ∈ W, V.modulus
  have hc : 0 ≤ c := Finset.sum_nonneg fun V _ => V.modulus_nn
  let δ := min d 1 / 2
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨ε,hε,_,a⟩ := small (c+2*A*L.card) δ hδ
  have b : 0 ≤ 2*A*L.card*ε := by positivity
  have f : 0 ≤ c * ε := by positivity
  obtain ⟨F,v,hv⟩ := he _ hε
  have k (V : Pack E) (l : V ∈ W) : (p.pull (F ∘ v)).cost V + δ ≤ p.cost V + min d 1 := by
    have z := p.motion V id (F ∘ v) (δ:=ε)
      (fun i _ => by rw [hp.metric,dist_comm];exact hv _)
    rw [Tariff.pull_id] at z
    have y : V.modulus ≤ c := Finset.single_le_sum (f:=Pack.modulus)
      (fun s _ => s.modulus_nn) l
    unfold δ at *
    linarith only [mul_le_mul_of_nonneg_right y hε.le,z,a,b]
  refine ⟨F,v,W,L,δ,A,hδ,hA,Finset.subset_union_right,fun V hV =>
    (k V hV).trans (add_le_add le_rfl (min_le_right _ _)),?_⟩
  intro q H
  have z := test q fun V hV => by
    have s : V ∈ W := Finset.mem_union_left _ hV
    exact ((H V s).trans (k _ s)).trans (add_le_add le_rfl (min_le_left _ _))
  have y (l : E × E) : dist l.1 l.2 - q.gap l.1 l.2 ≤
      dist (F (v l.1)) (F (v l.2)) - q.gap l.1 l.2 + 2*ε := by
    have u := dist_triangle l.1 (F (v l.1)) l.2
    rw [dist_comm l.1 (F _)] at u
    linarith only [u,dist_triangle (F (v l.1)) (F (v l.2)) l.2,hv l.1,hv l.2]
  have e := Finset.sum_le_sum (s:=L) fun l _ => y l
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at e
  unfold δ at a
  linarith only [a,f,min_le_right d 1,z,mul_le_mul_of_nonneg_left e hA]


end
end Ledger.Smooth
