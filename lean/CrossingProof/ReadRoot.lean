import CrossingProof.ReadCut
import CrossingProof.SignedDigits

/- Chapter 8. §8.2. Close the last edge with a signed table at the root. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch.Decoder

open Crossing
variable {w s d : ℕ}
open Node Network
variable {l r : List (Fin s)} {L R : Bdy w s → Label d → ℤ}

lemma finish (h : Decoder (List.ofFn id) L) (g : Label d → ℤ)
    (hg : ∀ i, |g i| ≤ 1) (e : ℤ) :
    ∃ t : Piece s, t.e = e ∧ t.small (3*d+2*w) ∧
      ∀ x : Bdy w s, t.eval (encode x) = ∑ i, g i * L x i := by
  obtain ⟨V,_,A,p,t,a,aw,ap,at',av,ae⟩ := h
  simp only [List.length_ofFn,List.map_ofFn,Function.comp_id] at at' av ae
  let f (i : Label d) := [diag i]
  let C := box f g
  have inj : Function.Injective f := fun _ _ k => diag_inj (List.cons.inj k).1
  let j : Joint C A [] (port 0) [] p t := ⟨good _ _ (k:=1) (by decide),a⟩
  have wc : ∀ x, (C.rule x).Small (3*d+2*w) := by
    refine Node.small f g ?_ ?_ hg
    · rw [Nat.card_fin]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    intro i z hz
    rw [List.mem_singleton.mp hz]
    exact (fits_diag i).mono (by omega)
  have len : j.legs.length = s := by simp [Joint.legs,at']
  have cnt : Nat.card (Unit ⊕ V) ≤ 3*s := by simp [Nat.card_sum];omega
  obtain ⟨u,eu,wu,read⟩ := j.graft.to_piece j.good len (j.small wc aw) cnt e
  refine ⟨u,eu,wu,fun x => ?_⟩
  rw [read,← List.nil_append (List.ofFn _),← List.append_nil ([] ++ _),
    j.eval_graft diag diag_inj ap rfl (by simp [at'])]
  apply Finset.sum_congr rfl
  intro i _
  rw [ae,diag_swap]
  exact congrArg (· * L x i) (Node.eval f g (k:=1) (by decide) (fun _ => rfl) inj i)

end SumProductProof.Patch.Decoder

end

