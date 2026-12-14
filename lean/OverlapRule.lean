import LocalWeights

/- The copying constraint involves only the overlap of the original two supports. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Copy
noncomputable section
open Classical
open Real (log exp)

variable {S I J : Type} [Fintype I] {q : ℕ}

abbrev Cell (I : Type) (q : ℕ) := (I → Fin q) × (I → Fin q) × Fin q
abbrev panel (u : I → S) (z : S) (q : ℕ) :=
  (Board.shared u (Fin q)).prod ((Board.shared u (Fin q)).prod (Board.atom z (Fin q)))

def n (x : Fin q) : ℤ := x.val

def difference (o : I) (v : I → Fin q) : ℤ :=
  (∑ i, n (v i)) - Fintype.card I * n (v o)

def rule (o : I) (a : Cell I q) : ℤ :=
  n a.2.2 - n (a.1 o) - difference o a.2.1

def limit (I : Type) [Fintype I] (q : ℕ) := (1 + Fintype.card I) * q

lemma bounds (o : I) (a : Cell I q) : |rule o a| ≤ limit I q := by
  have l (x : Fin q) : 0 ≤ n x ∧ n x ≤ q := by unfold n; omega
  have b : (∑ i, n (a.2.1 i)) ≤ (Fintype.card I:ℤ)*q := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (l (a.2.1 i)).2)
  have g : 0 ≤ ∑ i, n (a.2.1 i) := Finset.sum_nonneg fun i _ => (l _).1
  have h := mul_le_mul_of_nonneg_left (l (a.2.1 o)).2 (by positivity : 0 ≤ (Fintype.card I:ℤ))
  have r := mul_nonneg (by positivity : 0 ≤ (Fintype.card I:ℤ)) (l (a.2.1 o)).1
  unfold rule difference limit
  push_cast
  apply abs_le.mpr
  constructor <;> linarith only [l a.2.2,l (a.1 o),b,g,h,r]

lemma supp (u : I → S) (z : S) (q : ℕ) : (panel u z q).supp ⊆ Set.range (more u z) := by
  rw [more_image]
  rintro s ⟨a,b,h⟩
  by_contra e
  apply h
  have w (i : I) (hs : s = u i) : False := e (Or.inr ⟨i,hs.symm⟩)
  exact ⟨fun i hs => (w i hs).elim,fun i hs => (w i hs).elim,fun hs => (e (Or.inl hs)).elim⟩

lemma local_rule (u : I → S) (z : S) (q : ℕ) (o : I) :
    (panel u z q).LocalWeight (rule o) := by
  unfold rule difference
  apply Board.LocalWeight.sub
  · apply Board.LocalWeight.sub
    · apply Board.At.weight (s:=z)
      exact fun a b h => congrArg n (h.2.2 rfl)
    apply Board.At.weight (s:=u o)
    exact fun a b h => congrArg n (h.1 o rfl)
  apply Board.LocalWeight.sub
  · apply Board.LocalWeight.sum
    intro i
    apply Board.At.weight (s:=u i)
    exact fun a b h => congrArg n (h.2.1 i rfl)
  apply Board.At.weight (s:=u o)
  intro a b h
  exact congrArg (fun x => Fintype.card I * n x) (h.2.1 o rfl)


end
end Ledger.Copy
