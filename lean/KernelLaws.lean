import BoardKernel

/- Kernels compose and may be used independently on the factors of a power. -/
set_option autoImplicit false
set_option maxHeartbeats 845000
namespace Ledger.Board
noncomputable section
open Classical
open Real (log exp)

variable {S X Y Z I J K : Type} {B : Board S X} {C : Board S Y} {D : Board S Z}
    [CommSemiring K] {f : X → K} {g : Y → K} {h : Z → K}

lemma Res.trans [Finite X] [Finite Y] (u : B.Res f C g) (v : C.Res g D h) : B.Res f D h := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  rw [res_iff] at u v ⊢
  obtain ⟨p,hp,e⟩ := u
  obtain ⟨q,hq,k⟩ := v
  let M := (B.prod D).prod C
  have a : M.Local (B.prod C) (fun w => (w.1.1,w.2)) := fun _ _ _ b => ⟨b.1.1,b.2⟩
  have b : M.Local (C.prod D) (fun w => (w.2,w.1.2)) := fun _ _ _ c => ⟨c.2,c.1.2⟩
  refine ⟨_,((hp.pull a).mul (hq.pull b)).contract,fun z => ?_⟩
  simp only [k,e,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

lemma Res.tmul {P : Board S I} {u : I → K}
    [Finite X] [Finite Z] (a : B.Res f C g) (b : D.Res h P u) :
    (B.prod D).Res (Ledger.tmul f h) (C.prod P) (Ledger.tmul g u) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Z
  rw [res_iff] at a b ⊢
  obtain ⟨p,hp,e⟩ := a
  obtain ⟨q,hq,k⟩ := b
  let M := (B.prod D).prod (C.prod P)
  have r : M.Local (B.prod C) (fun w => (w.1.1,w.2.1)) := fun _ _ _ i => ⟨i.1.1,i.2.1⟩
  have t : M.Local (D.prod P) (fun w => (w.1.2,w.2.2)) := fun _ _ _ i => ⟨i.1.2,i.2.2⟩
  refine ⟨_,(hp.pull r).mul (hq.pull t),fun z => ?_⟩
  simp only [tmul_apply,e,k,Finset.sum_mul_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact mul_mul_mul_comm .. 

def manyKernel (p : X × Y → K) (n : ℕ) (w : (Fin n → X) × (Fin n → Y)) :=
  ∏ i, p (w.1 i,w.2 i)

lemma Pure.manyKernel {p : X × Y → K} (hp : (B.prod C).Pure p) (n : ℕ) :
    ((B.pow n).prod (C.pow n)).Pure (Board.manyKernel p n) := by
  refine Pure.prod (D:=Finset.univ) (f:=fun (i : Fin n) (w : (Fin n → X) × (Fin n → Y)) => p (w.1 i,w.2 i)) fun i _ => ?_
  exact hp.pull (C:=(B.pow n).prod (C.pow n)) (u:=fun w => (w.1 i,w.2 i)) (fun _ _ _ h => ⟨h.1 i,h.2 i⟩)

lemma kernel_power [Fintype X] {p : X × Y → K} (hg : ∀ y, g y = ∑ x, f x * p (x,y))
    (n : ℕ) (y : Fin n → Y) : tpow g n y = ∑ x, tpow f n x * manyKernel p n (x,y) := by
  simp only [tpow_apply,hg,manyKernel,← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (κ:=fun _ : Fin n => X) (fun i x => f x * p (x,y i))

lemma Res.pow [Finite X] (u : B.Res f C g) (n : ℕ) :
    (B.pow n).Res (tpow f n) (C.pow n) (tpow g n) := by
  let _ := Fintype.ofFinite X
  rw [res_iff] at u ⊢
  obtain ⟨p,hp,he⟩ := u
  exact ⟨_,hp.manyKernel n,kernel_power he n⟩

lemma Res.hom [Finite X] {F A : Type} [CommSemiring A] [FunLike F K A] [RingHomClass F K A]
    (r : B.Res f C g) (j : F) : B.Res (j ∘ f) C (j ∘ g) := by
  let _ := Fintype.ofFinite X
  rw [res_iff] at r ⊢
  obtain ⟨k,hk,e⟩ := r
  exact ⟨_,hk.map j,fun y => by simp [e,map_sum]⟩

end
end Ledger.Board
