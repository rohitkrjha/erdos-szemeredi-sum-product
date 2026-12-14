import CrossingProof.Rates
import CrossingProof.OneStep

/- Chapter 8. §8.2. Choose the precision before the coefficient bound at each level. The recursive call is uniform over all smaller energies. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch.Polygon

open Filter Crossing

theorem descent (cross : CrossingRule) (N J : ℕ) (hj : 0 < J)
    (hN : N*N ≤ J) (k : ℕ) :
    ∀ C A D : ℕ, 0 < D → ∀ᶠ w in atTop,
      ∀ s : ℕ, 0 < s → s ≤ N → ∀ P : Polygon N w s, P.Small C →
      P.energy < k*(2*(w/J)) → P.Approx (A*w) (w/D) := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro C A D hd
    let R := (2*C+A+2)*(2*J)
    have h2 : 0 < D*2 := by omega
    obtain ⟨B,hb⟩ := cross R (D*2) h2
    have recurse := ih (C+4*B+4) (B+A+2) (D*2) h2
    filter_upwards [(tendsto_div_const J hj).eventually hb,recurse,
      eventually_exp (2*C+100) 2 D hd,eventually_ge_atTop J] with w rule recw grow hw
    intro s hs sn P h e
    let b := w/J
    have small : b ≤ w := Nat.div_le_self .. 
    have pos : 0 < w := hj.trans_le hw
    by_cases plan : Noncrossing (P.web.Fat b)
    · have cuts := (Nat.mul_le_mul_right b hN).trans (Nat.mul_div_le ..)
      have a : w/D ≤ w := Nat.div_le_self ..
      have slack := grow.trans (Nat.pow_le_pow_right (by decide)
        (show w/D ≤ 35*w by omega))
      rw [add_mul] at grow slack
      exact Approx.leaf (h.thin cuts hs sn (by omega) plan) h (by omega)
    obtain ⟨z⟩ := spot plan
    obtain ⟨r,t,hr,ht,htest⟩ := rule
    refine z.replace h small (p:=R*b) (m:=(B+A+2)*w) (b:=b/(D*2)) (c:=w/(D*2))
      t ht ?_ ?_ hr ?_ ?_ ?_
    · intro y
      obtain ⟨v,hv⟩ := htest (z.a y) (z.b y) (z.c y) (z.d y)
      refine ⟨_,⟨v,rfl⟩,?_⟩
      rw [Below,zpow_neg,zpow_natCast,Spot.test]
      push_cast
      exact hv
    · intro Q hq drop
      apply recw s hs sn Q hq
      rw [Nat.succ_mul] at e
      exact Nat.lt_of_add_lt_add_right (drop.trans_lt e)
    · have le := Nat.div_le_div_right (c:=D*2) small
      rw [← Nat.div_div_eq_div_mul w] at le ⊢
      omega
    · have lower := Nat.mul_le_mul_left (2*C+A+2) (div_lower w J hj hw)
      rw [← mul_assoc (2*C+A+2) (2*J)] at lower
      apply le_trans _ lower
      rw [add_mul,add_mul,mul_assoc]
      omega
    · have h1 := Nat.mul_le_mul_left B small
      have h2' := (Nat.div_le_self b (D*2)).trans small
      rw [add_mul,add_mul]
      omega

end SumProductProof.Patch.Polygon

end

