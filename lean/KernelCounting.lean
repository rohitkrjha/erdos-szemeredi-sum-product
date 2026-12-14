import MapError

/- Chapter 7. Count the integral local kernels needed for each real evaluation. One basis index per site suffices. -/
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

variable {u v : X → ℝ} {k r : ℕ}

def Kernels (P : Board S X) (u : X → ℝ) (k : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (c : I → ℝ) (f : I → X → ℤ),
    Fintype.card I ≤ k ∧ (∀ i, P.Pure (f i)) ∧ ∀ x, u x = ∑ i, c i * (f i x:ℝ)

lemma Kernels.orig {f : S → X → ℤ} (h : ∀ s, P.At s (f s)) (D : Finset S) :
    Kernels P (fun x => (intMap f D x:ℝ)) 1 :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => intMap f D, by simp,
   fun _ => Board.Pure.prod (f:=f) (fun i _ => (h i).pure),by simp⟩

lemma Kernels.sub (h : Kernels P u k) (g : Kernels P v r) : Kernels P (u-v) (k+r) := by
  obtain ⟨I,F,c,f,a,b,e⟩ := h
  obtain ⟨J,G,d,l,p,q,w⟩ := g
  refine ⟨I ⊕ J,inferInstance,Sum.elim c (-d),Sum.elim f l,?_,?_,fun x => ?_⟩
  · rw [Fintype.card_sum]; exact Nat.add_le_add a p
  · rintro (i|j)
    · exact b _
    exact q _
  simp only [Pi.sub_apply,e,w,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,
    neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]

lemma Kernels.lifted {a : S → X → Coef d} (h : ∀ s, P.At s (a s)) (m : ℕ) (D : Finset S)
    (i : Fin (d+1)) : Kernels P (realMap a m D i) ((d+1)^D.card) := by
  let T := ↥D → Fin (d+1)
  let v (t : T) (s : ↥D) (x : X) := a s x (t s)
  refine ⟨T,inferInstance,fun t => ∏ s : ↥D, basis m (t s) i,
    fun t x => ∏ s : ↥D, v t s x,?_,fun t => ?_,fun x => ?_⟩
  · simp [T]
  · refine Board.Pure.prod (f:=v t) (fun s _ => Board.At.pure (s:=s.val) ?_)
    intro x y e
    exact congrFun (h _ x y e) _
  rw [realMap,← Finset.prod_attach D]
  simp only [Finset.attach_eq_univ,evalZ,Int.cast_prod,← Finset.prod_mul_distrib,v]
  exact Fintype.prod_sum (κ:=fun _ : ↥D => Fin (d+1))
    (fun s j => basis m j i * (a s x j:ℝ))

end Ledger.Lift

end

