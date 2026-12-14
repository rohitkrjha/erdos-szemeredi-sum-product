import BinarySum

/- The summation bound has the exact logarithm of the number of
choices, including for nonbinary alphabets. -/
set_option autoImplicit false
set_option maxHeartbeats 790000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X I : Type} [Finite X] [Fintype I] {B : Board S X}
    {H : Book S} {p : ℕ} {ρ a : ℝ} {R : S → S → Prop} {D : Finset S}

def multi {n : ℕ} (f : I → X → ℤ) (t : Fin n → I) (z : Fin n → X) :=
  ∏ i, f (t i) (z i)

omit [Finite X] in
lemma multi_sum (f : I → X → ℤ) (n : ℕ) :
    tpow (∑ i, f i) n = ∑ t : Fin n → I, multi f t := by
  ext z
  simp only [tpow_apply, Finset.sum_apply, multi]
  exact Fintype.prod_sum (κ:=fun _ => I) (fun i j => f j (z i))

omit [Fintype I] in
lemma Tight.multi_of {f : I → X → ℤ} (hf : ∀ j, Tight H p ρ R B (f j) a)
    {n : ℕ} (t : Fin n → I) :
    Tight H p ρ R (B.pow n) (multi f t) (n*a) := by
  induction n with
  | zero =>
    apply Tight.initial
    rw [show multi f t = 1 by ext; simp [multi],H.single]
    simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*a)]
    refine ((hf (t 0)).product (ih (fun j => t j.succ))).pull
      (f:=peel n X) (fun s z z' => (peel_rel B s z z').mp) ?_
    intro z
    rw [multi,Fin.prod_univ_succ]
    rfl

lemma Tight.sum {f : I → X → ℤ} (hD : D.Nonempty) (hs : B.supp ⊆ D) (hr : Inside D R)
    (hf : ∀ j, Tight H p ρ R B (f j) a) :
    Tight H p ρ R B (∑ j, f j) (a+H.width D*log (Fintype.card I)) := by
  apply Tight.tight
  intro ε he
  obtain ⟨n,hn,h⟩ := ((Filter.eventually_gt_atTop (0:ℕ)).and (big he (H.toll D))).exists
  apply Tight.root hn
  rw [multi_sum]
  have hh := Tight.rounded hD ((B.supp_pow n).trans hs) hr (multi (n:=n) f)
    (fun t => Tight.multi_of hf t)
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow] at hh
  exact hh.mono (by linarith only [h])


end
end Ledger
