import RowEnergy
import LocalFactors

/- Chapter 7. Use representatives of the site equivalences as local indices. Each map respects the required equivalences and all nontrivial input coordinates can be detected. -/
set_option autoImplicit false
set_option maxHeartbeats 1640000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}
variable {S X Y J : Type} {P : Board S X} {Q : Board S Y} {D : Finset S}
    {m l : ℕ} {B δ : ℝ}

def Covers (P : Board S X) (D : Finset S) : Prop :=
  ∀ s, s ∉ D → ∀ x y, P.rel s x y

lemma Covers.pow (h : Covers P D) (n : ℕ) : Covers (P.pow n) D :=
  fun s hs x y i => h s hs (x i) (y i)

def realMap (a : S → X → Coef d) (m : ℕ) (D : Finset S) (i : Fin (d+1)) (x : X) : ℝ :=
  ∏ s ∈ D, evalZ m (a s x) i

variable [Fintype X] [Fintype Y] [Fintype J]

lemma Errors.localMap (h : Errors d l m B δ) (p : Covers P D) (z : X × Y)
    {u : S → X × Y → ℝ} (v : ∀ s, (P.prod Q).At s (u s))
    (f : J → X → ℤ) (r : J → ℝ) (hf : ∀ j, Arch (f j) (r j)) :
    ∃ a : S → X × Y → Coef d, (∀ s, (P.prod Q).At s (a s)) ∧
      (∀ s i, Good m l B δ (u s i) (a s i)) ∧
      ∀ (i : Fin d) j y,
        |∑ x, (f j x:ℝ) * realMap a m D i.succ (x,y)| ≤
          exp (δ*l)^D.card * ((d:ℝ) * (Fintype.card J * (Fintype.card Y:ℝ))) * exp (r j) := by
  let T := Fin d × J × Y
  let k (s : S) (w : X × Y) := (P.prod Q).replace s z w
  let q (s : S) (t : T) (x : X) := k s (x,t.2.2)
  have kt (s : S) (w) : (P.prod Q).rel s (k s w) w := (P.prod Q).part ..
  obtain ⟨a,ha,e⟩ := h.rows u D (fun t : T => t.1) q (fun t => f t.2.1)
    (fun t => r t.2.1) (fun t => hf _) (by
      intro t x y _ _ g
      apply P.detect
      intro s
      by_cases hs : s ∈ D
      · have a := kt s (x,t.2.2)
        rw [show k s (x,t.2.2) = k s (y,t.2.2) from g s hs] at a
        exact P.trans (P.symm a.1) (kt s (y,t.2.2)).1
      exact p s hs _ _)
  refine ⟨fun s w => a s (k s w),fun s x y g => congrArg (a s) ((P.prod Q).get_eq s z _ _ g),
    fun s w => ?_,fun i j y => ?_⟩
  · rw [← v s _ _ (kt s w)]
    exact ha _ _
  simpa only [q,realMap,T,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using e (i,j,y)

end Ledger.Lift

end

