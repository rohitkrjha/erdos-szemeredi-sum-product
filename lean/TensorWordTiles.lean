import ClosedSum
import ComparisonFromPrices

/- Tensor words with their actual formats, including the empty word. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S X Y I J : Type} [Finite X] {P : Board S X} {f : X → ℤ}
    {v : I → X → ℤ} {A B : Menu S} {n : ℕ}

omit [Finite X] in
lemma multi_live (h : ∀ i, v i ≠ 0) (t : Fin n → I) : multi v t ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.mp (h i)
  have he : (∏ i, v (t i) (x (t i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hx (t i))
  exact fun hz => he (congrFun hz (fun i => x (t i)))

def Pack.letter (P : Board S X) (h : f ≠ 0) : Pack S := ⟨X,P,f,h⟩

def Pack.tensor (P : Board S X) (h : ∀ i, v i ≠ 0) (t : Fin n → I) : Pack S :=
  letter (P.pow n) (multi_live h t)

lemma Tile.tensor (P : Board S X) (h : ∀ i, v i ≠ 0) (t : Fin n → I) :
    make (Pack.tensor P h t) = ∏ i, make (Pack.letter P (h (t i))) := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty,Finset.prod_empty]
    apply make_eq.mpr
    refine ⟨Equiv.ofUnique (Fin 0 → X) Unit,fun s x y => ?_,fun x => ?_⟩
    · exact ⟨fun _ => trivial,fun _ i => Fin.elim0 i⟩
    change multi v t x = 1
    simp [multi]
  | succ n ih =>
    rw [Fin.prod_univ_succ,← ih (fun i => t i.succ)]
    apply make_eq.mpr
    refine ⟨peel n X,fun s => peel_rel P s,fun x => ?_⟩
    change multi v t x = tmul (v (t 0)) (multi v (fun i : Fin n => t i.succ)) (peel n X x)
    exact Fin.prod_univ_succ (fun i => v (t i) (x i))

omit [Finite X] in
lemma pow_live (h : f ≠ 0) (n : ℕ) : tpow f n ≠ 0 :=
  multi_live (v:=fun _ : Unit => f) (fun _ => h) (fun _ => ())

def Pack.block (P : Board S X) (h : f ≠ 0) (n : ℕ) : Pack S :=
  letter (P.pow n) (pow_live h n)

lemma Tile.block (P : Board S X) (h : f ≠ 0) (n : ℕ) :
    make (Pack.block P h n) = make (Pack.letter P h)^n := by
  have e := tensor (v:=fun _ : Unit => f) P (fun _ => h) (fun _ : Fin n => ())
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at e
  exact e

end
end Ledger
