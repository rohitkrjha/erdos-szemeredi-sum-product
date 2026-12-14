import CrossingProof.FaceGradient

/- Chapter 8. §8.3. Euler's inequality by dimension. An edge costs two darts, a face uses at least three and the k exceptional coordinates contribute at most k to the rank. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Euler

variable {D J : Type} [Fintype D] {src : D → J} {rev rot : D → D}

open Module LinearMap

lemma euler_bound [Fintype J] (src : D → J) (rev rot : D → D)
    (r : Function.Involutive rev) (nf : ∀ d, rev d ≠ d)
    (v : ∀ d, src (rot d) = src d)
    (one : ∀ d, (rot ∘ rev) d ≠ d) (two : ∀ d, (rot ∘ rev) ((rot ∘ rev) d) ≠ d)
    {k : ℕ} (test : (D → ℚ) →ₗ[ℚ] (Fin k → ℚ))
    (localArea : ∀ x, flux src x = 0 → (∀ d, x (rev d) = -x d) → test x = 0 →
      ∃ c : D → ℚ, (∀ d, c (rot d)-c d = x d) ∧
        ∀ y, flux src y = 0 → (∀ d, y (rev d) = -y d) →
          dot (fun d => 2*c d+x d) y = 0) :
    Fintype.card D ≤ 6*(Fintype.card J+k) := by
  let _ := Fintype.ofFinite (Cycles rev)
  let _ := Fintype.ofFinite (Cycles (rot ∘ rev))
  let A := (flux src).prod ((symPart rev).prod test)
  let B := changeAlong rev rot
  have contain : ker A ≤ LinearMap.range B := by
    intro x hx
    change (flux src x,symPart rev x,test x) = (0,0,0) at hx
    obtain ⟨a,b,t⟩ := (by simpa only [Prod.mk.injEq] using hx :
      flux src x = 0 ∧ symPart rev x = 0 ∧ test x = 0)
    have op := (sym_zero r _).mp b
    obtain ⟨c,g,h⟩ := localArea x a op t
    exact face_values r v x c op g h
  have ka := (Submodule.finrank_mono contain).trans (LinearMap.finrank_range_le B)
  have ra := Submodule.finrank_le (LinearMap.range A)
  have total := A.finrank_range_add_finrank_ker
  have edges := at_least_two rev nf
  have faces := at_least_three (rot ∘ rev) one two
  simp only [finrank_prod,finrank_pi,Fintype.card_fin,Nat.card_eq_fintype_card] at ka ra total edges faces
  omega

end SumProductProof.Map.Euler

end

