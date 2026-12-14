import CrossingProof.InitialStage

/- Chapter 8. §8.4. At the final round transfer all statements to the alphabet of actual endpoints. Preserve the sharper bounds for the binary encoding. -/
set_option autoImplicit false
set_option maxHeartbeats 2250000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params.Plan

variable (p : Params) (m z t : ℕ) (s : Scale)
variable {X : Type} {b : X → ℕ} (S : ∀ a, Slab (b a))
variable {S}
variable {p m z t s} {e : ℕ} (π : p.Plan m z t s e)
include π

lemma finish (u : p.Stage m z t s S s.T) :
    ∃ g : Compression s z t S, g.Sharp (p.K+2+(t+50)) := by
  have wide : (p.K+1)*width t s s.T+3 ≤ s.B (t+100) :=
    π.final_width.trans (s.B_mono (by omega))
  let g : Compression s z t S := {
    D := u.D
    dim := u.dim_le.trans π.dimensions
    costGate := u.G
    slope := u.ok.slope
    limit := u.ok.limit
    kit := fun a => (u.U a).trim
    tiny := fun a => (u.well a).tiny_trim wide π.final_cap
    near := by
      intro I _ a h x j hj
      rw [Kit.Refines.value (fun i => (u.U (a i)).trimRefines),← p.quota_end]
      exact (u.invariant a h x j hj).1
    bounds := by
      intro I _ a h x j hj c
      change u.G.Accept j (bill c) → _
      intro active
      have bound := (u.invariant a h x j hj).2
      rw [ite_eq_right s.T_pos.ne',quota_end] at bound
      obtain ⟨v,d⟩ := bound.of_proj (fun i => (u.U (a i)).untrim) c active
      exact ⟨(size_le_volume p.qpos c).trans v,d,u.ok.nonpos active⟩ }
  refine ⟨g,u.dim_le,fun a => ((u.well a).trim_counts π.final_width).1,
    fun a => ((u.well a).trim_counts π.final_width).2,?_,?_⟩
  · intro a r
    exact ((u.well a).heat r).trans (by omega)
  intro a r d
  exact ((u.well a).charge r d).trans (by exact_mod_cast p.cap_end t s)

end SumProductProof.Grammar.Params.Plan

end

