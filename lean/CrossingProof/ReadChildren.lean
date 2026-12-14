import CrossingProof.ReadCut

/- Chapter 8. §8.2. Insert the right child before the left so the exposed inputs remain in their prescribed order. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch.Decoder

open Crossing
variable {w s d : ℕ}
open Node Network
variable {l r : List (Fin s)} {L R : Bdy w s → Label d → ℤ}

lemma fork (a : Decoder l L) (b : Decoder r R)
    (g : Label d → Label d → Label d → ℤ) (h : ∀ i j k, |g i j k| ≤ 1) :
    Decoder (l++r) (fun x k => ∑ i, (∑ j, g i j k * R x j) * L x i) := by
  obtain ⟨V,_,A,p,t,ad,aw,ap,at',av,ae⟩ := a
  obtain ⟨W,_,B,q,u,bd,bw,bp,bt,bv,be⟩ := b
  let val (a : Triple d) := g a.2.1 a.2.2 a.1
  let C := box outputs val
  let j : Joint C B [port 0,port 1] (port 2) [] q u := ⟨good _ _ (k:=3) (by decide),bd⟩
  let z := u.map (@right Unit W) ++ []
  let y : Joint j.graft A [left (port 0)] (left (port 1)) z p t := ⟨j.good,ad⟩
  have legs : y.legs = left (left (port 0)) :: (t.map right ++ z.map left) := by simp [Joint.legs]
  have wC := join_width g h w
  refine ⟨_,inferInstance,y.graft,left (left (port 0)),t.map right ++ z.map left,legs ▸ y.good,
      y.small (j.small wC bw) aw,fun a => ⟨(a (Sum.inl (Sum.inl ()))).1,rfl⟩,
      by simp [z,at',bt],?_,?_⟩
  · simp only [Nat.card_sum,Nat.card_eq_fintype_card (α:=Unit),Fintype.card_unit,List.length_append]
    omega
  intro x k
  have read (i : Label d) : j.graft.eval j.legs ([diag k,diag i] ++ r.map (encode x)) =
      ∑ a, g i a k * R x a := by
    rw [← List.append_nil ([_,_] ++ _),j.eval_graft diag diag_inj bp rfl (by simp [bt])]
    apply Finset.sum_congr rfl
    intro m _
    rw [be,diag_swap]
    exact congrArg (· * R x m) (Node.eval outputs val (k:=3) (by decide)
      (fun _ => rfl) output_inj (k,i,m))
  rw [← legs,List.map_append]
  change y.graft.eval y.legs ([diag k] ++ l.map (encode x) ++ r.map (encode x)) = _
  rw [y.eval_graft diag diag_inj ap rfl (by simp [at'])]
  apply Finset.sum_congr rfl
  intro i _
  rw [ae,diag_swap]
  exact congrArg (· * L x i) (read i)

end SumProductProof.Patch.Decoder

end

