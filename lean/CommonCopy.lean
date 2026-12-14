import CopyingFilter
import CopiedCoefficient

/- One rank bound for the entire monomial family. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Copy
noncomputable section
open Classical
open Real (log exp)

variable {S I J : Type} [Fintype I] {q : ℕ}

variable (e : I → J) (o : I)

lemma evaluate (a : Out I J q) {r : ℚ} (_hr : 0 < r) :
    coeff e o a * r ^ level e o a =
    shared J (Fin q) ℚ (old a) *
      ((if rule o (parts e a) = 0 then 1 else 0) * r ^ weight o (parts e a)) := by
  rw [← mul_assoc]
  change _ = coeff e o a * r ^ weight o (parts e a)
  by_cases h : coeff e o a = 0
  · simp [h]
  obtain ⟨b,d⟩ := rules e o a h
  have t : 0 ≤ weight o (parts e a) := by
    by_contra! v
    obtain ⟨g,w⟩ := exact_face (a:=parts e a) o (fun _ => b _ _) d v.le
    exact v.ne (face_zero (a:=parts e a) o (fun _ => b _ _) g w).2
  rw [level,← zpow_natCast,Int.toNat_of_nonneg t]

variable [Finite J] [NeZero q] (u : J → S) (z : S)
def input (u : J → S) (e : I → J) (z : S) (q : ℕ) [NeZero q] : Pack S :=
  (Pack.diag u (Fin q)).pair (Pack.diag (more (u ∘ e) z) (Label I q))
def output (u : J → S) (e : I → J) (z : S) (q : ℕ) [NeZero q] : Pack S :=
  (Pack.diag (more u z) (Fin q)).pair (Pack.diag (u ∘ e) (Fin q))

def copy (o : I) : Degenerates (input u e z q) (output u e z q) where
  a := coeff e o
  w := level e o
  initial a := by
    unfold output
    rw [Pack.rat_pair,Pack.diag_rat,Pack.diag_rat]
    exact first e o a
  restrict r hr := by
    unfold input output
    rw [Pack.rat_pair,Pack.diag_rat,Pack.diag_rat]
    have k := (Board.res_refl (Board.shared u (Fin q)) (shared J (Fin q) ℚ)).tmul
      (filter (u ∘ e) z q o hr)
    let f (a : Out I J q) := (old a,parts e a)
    apply k.trans
    have h : ((Board.shared (more u z) (Fin q)).prod (Board.shared (u ∘ e) (Fin q))).Local
        ((Board.shared u (Fin q)).prod (panel (u ∘ e) z q)) f := by
      intro s a b g
      exact ⟨fun j => g.1 (some j),fun i => g.1 (some (e i)),g.2,g.1 none⟩
    change Board.Res _ _ ((Board.shared (more u z) (Fin q)).prod
      (Board.shared (u ∘ e) (Fin q))) (fun a : Out I J q => coeff e o a * r ^ level e o a)
    simp_rw [evaluate e o _ hr]
    exact Board.res_pull _ h


end
end Ledger.Copy
