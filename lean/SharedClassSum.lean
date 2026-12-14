import TensorWordTiles
import WordHistograms

/- One representative and one copy of the diagonal suffice for a complete multiplicity class. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S X Y I J : Type} [Finite X] {P : Board S X} {f : X → ℤ}
    {v : I → X → ℤ} {A B : Menu S} {n : ℕ}

lemma Pack.zeros (U : Pack S) (Q : Board S Y) : U.B.Res U.rat Q 0 := by
  let x := Classical.arbitrary U.X
  have t := Board.res_pull_mul U.rat (B:=U.B)
    (f:=fun _ : Y => x) (fun _ _ _ _ => U.B.refl _ _) (Q.pure_const (0:ℚ))
  simp only [mul_zero] at t
  exact t

variable [Fintype I] [Nonempty I] [Finite J] [Nonempty J] {u : J → S}

def sliceWord (v : I → X → ℤ) (d : I → Fin (n+1)) (t : Fin n → I) :
    (Fin n → X) → ℚ :=
  if histogram t = d then Int.cast ∘ multi v t else 0

lemma sliceBuilt (hs : P.supp ⊆ Set.range u) (h : ∀ i, v i ≠ 0)
    (ha : ∀ i, Tile.make (Pack.letter P (h i)) ∈ A.val) (d : I → Fin (n+1)) :
    Built ((A * Menu.just (Tile.diag u I))^n) (P.pow n) (∑ t, sliceWord v d t) := by
  by_cases g : ∃ t : Fin n → I, histogram t = d
  · obtain ⟨w,rfl⟩ := g
    let W := Pack.tensor P h w
    let L := Pack.diag u (Fin n → I)
    have k (t : Fin n → I) : W.B.Res W.rat (P.pow n) (sliceWord v (histogram w) t) := by
      unfold sliceWord
      split
      next e =>
        have a : Tile.make (Pack.tensor P h t) = Tile.make W := by
          unfold W
          rw [Tile.tensor,Tile.tensor]
          exact same_histogram (fun i => Tile.make (Pack.letter P (h i))) e
        exact (Tile.make_eq.mp a).take
      exact W.zeros _
    refine ⟨W.pair L,?_,?_⟩
    · rw [mul_pow,← map_pow,Tile.diag_power]
      refine Menu.mem_mul.mpr ⟨Tile.make W,?_,Tile.make L,Finset.mem_singleton.mpr rfl,rfl⟩
      unfold W
      rw [Tile.tensor]
      exact Menu.choices ha w
    rw [Pack.rat_pair]
    unfold L
    rw [Pack.diag_rat]
    have hp := (P.supp_pow n).trans hs
    exact Board.Res.labels (B:=W.B) hp hp k
  have z (t : Fin n → I) : sliceWord v d t = 0 := by
    simp [sliceWord,show histogram t ≠ d from fun e => g ⟨t,e⟩]
  simp only [z,Finset.sum_const_zero]
  exact Built.zero _ _

end
end Ledger
