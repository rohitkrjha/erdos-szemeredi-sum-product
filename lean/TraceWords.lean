import TraceBranch

/- Chapter 7. A word is represented exactly at the principal coordinate by a scalar times a sum of branches. Put the scalar outside so that only one scalar must be lifted at the full word length. -/
set_option autoImplicit false
set_option maxHeartbeats 1680000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

variable {S X Y : Type} {P : Board S X} {Q : Board S Y} {H H' : Graded S}
    {d w n m p q : ℕ} {γ K B b r t b' r' t' : ℝ}
    {F : Fin (d+1) → X → ℝ} {G : Fin (d+1) → Y → ℝ}
    {x y : Tile S} [Finite X] [Finite Y]

def Model (H : Graded S) (d w : ℕ) (γ K B : ℝ) (n : ℕ) (x : Tile S) (b r t : ℝ) :=
  ∃ U : Pack S, Tile.make U = x ∧ ∃ c : ℝ, |c| ≤ exp (K*n) ∧
    ∃ (I : Type) (_ : Fintype I) (p : I → ℕ) (f : I → Fin (d+1) → U.X → ℝ),
      Terms I r ∧ (∀ j, Branch H w γ K B n U.B (p j) (f j) b r t) ∧
      ∀ y, (U.x y:ℝ) = c * ∑ j, f j 0 y

lemma Model.enlarge (h : Model H d w γ K B n x b r t) (u : H ⊆ H')
    (hb : b ≤ b') (hr : r ≤ r') (ht : t ≤ t') :
    Model H' d w γ K B n x b' r' t' := by
  obtain ⟨U,e,c,hc,I,A,l,f,hi,k,o⟩ := h
  exact ⟨U,e,c,hc,I,A,l,f,hi.mono hr,fun j => (k j).enlarge u hb hr ht,o⟩

lemma Model.join (h : Model H d w γ K B n x b r t)
    (k : Model H d w γ K B m y b' r' t') :
    Model H d w γ K B (n+m) (x*y) (b+b') (r+r') (t+t') := by
  obtain ⟨U,rfl,c,hc,I,A,l,f,hi,s,o⟩ := h
  obtain ⟨V,rfl,v,hv,J,D,j,g,hj,a,u⟩ := k
  refine ⟨U.pair V,rfl,c*v,?_,I × J,inferInstance,fun e => l e.1 + j e.2,
    fun e i => tmul (f e.1 i) (g e.2 i),hi.join hj,fun e => (s _).join (a _),fun y => ?_⟩
  · rw [Nat.cast_add,mul_add]; exact abs_times hc hv
  change ((U.x y.1 * V.x y.2:ℤ):ℝ) = _
  rw [Int.cast_mul,o,u,mul_mul_mul_comm,Finset.sum_mul_sum,Fintype.sum_prod_type]
  rfl

lemma Model.idle (H : Graded S) (d w : ℕ) (γ K B : ℝ) :
    Model H d w γ K B 0 1 0 0 0 :=
  ⟨Pack.idle S,rfl,1,by simp,Unit,inferInstance,fun _ => 0,fun _ _ => 1,Terms.unit le_rfl,
    fun _ => Branch.idle H w d γ K B,fun y => by
      change ((1:ℤ):ℝ) = _
      simp⟩

end Ledger.Lift

end

