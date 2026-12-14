import PriceInterpolation

/- Exact homogeneity and subadditivity for a second sum of placements. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Least
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Nonempty I] {p q : Tariff E} {t : ℝ}

variable (h : Least p)
include h

lemma homogeneous (ht : 0 < t) (A : Menu E) :
    p.pull (fun a => t • a) A = t*p A := by
  rcases le_total t 1 with e|e
  · exact h.down ht e A
  let f := fun a : E => t • a
  have b := h.down (inv_pos.mpr ht) (inv_le_one_of_one_le₀ e) (Menu.send f A)
  change ((p.pull (fun a => t⁻¹ • a)).pull f) A = t⁻¹ * p.pull f A at b
  rw [Tariff.pull_twice,show ((fun a : E => t⁻¹ • a) ∘ f) = id from
    funext (fun _ => inv_smul_smul₀ ht.ne' _),Tariff.pull_id] at b
  rw [b,mul_inv_cancel_left₀ ht.ne']

omit [Nonempty I] in
lemma scale (f : I → E) (ht : 0 < t) (A : Menu I) :
    p.pull (fun i => t • f i) A = t*p.pull f A := by
  have b := h.homogeneous ht (Menu.send f A)
  rwa [← Tariff.pull_at, Tariff.pull_twice] at b

lemma subadd (f g : I → E) (A : Menu I) :
    p.pull (fun i => f i + g i) A ≤ p.pull f A + p.pull g A := by
  have k := Tariff.menu_mid (f := f) (g := g) A (fun i => h.metric.mid (f i) (g i))
  rw [h.scale _ (by norm_num : 0 < (1/2 : ℝ))] at k
  linarith only [k]

omit [Nonempty I] in
lemma cost (f : I → E) (ht : 0 < t) (U : Pack I) :
    (p.pull (fun i => t • f i)).cost U = t*(p.pull f).cost U :=
  h.scale f ht _


end
end Ledger.Least
