import RescaledErrors

/- Consequences of one proposed small-error decomposition of a nonzero power. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S X Y : Type} [Finite X] [Finite Y] {P : Board S X} {p : Tariff S}
  {x y z : X → ℤ} {a b c d : ℝ} {n m k : ℕ}
variable {D : Finset S}

structure Split (p : Tariff S) (D : Finset S) (n : ℕ) (r : ℝ) where
  U : Pack S
  covered : U.B.supp ⊆ D
  large : (n:ℝ) ≤ p.cost U
  m : ℕ
  pos : 0 < m
  E : U.X → ℤ
  Z : U.X → ℤ
  error : E ≠ 0
  main : Z ≠ 0
  split : (m:ℤ) • U.x = E + Z
  feeE : p.val U.B E ≤ ↑(p.cost U + p.tile (flag D))
  feeZ : p.val U.B Z ≤ ↑(p.cost U - n)
  normE : Arch E (log m - n)
  normZ : Arch Z (log m + n*r + log 2)

lemma create_split (ht : x ≠ 0) (hd : D.Nonempty) (hs : P.supp ⊆ D)
    (hn : 0 < n) (hm : 0 < m) (ha : 0 ≤ a) (u : Arch x (n*a))
    (h : (m:ℤ) • x = y+z) (k : Arch y (log m - n))
    (hc : p.book.val P z ≤ ↑(p.book.real P x - n)) : Nonempty (Split p D n a) := by
  have n0 : (0:ℝ) < n := by positivity
  have t := small_nonzero ht hm k n0 h
  let U := Pack.letter P ht
  have b : p.book.real P x = p.cost U := p.book_real U
  rw [b] at hc
  have e : (m:ℤ) ≠ 0 := by positivity
  have c : p.book.val P ((m:ℤ) • x) = ↑(p.cost U) := by
    rw [p.book.scale P _ e,p.book.val_eq_real _ ht,b]
  have l : (n:ℝ) ≤ p.cost U := by
    have a := (p.book.live P t).trans hc
    rw [← WithBot.coe_zero,WithBot.coe_le_coe] at a
    linarith only [a]
  have w : y ≠ 0 := by
    intro z0
    rw [z0,zero_add] at h
    rw [← h,c,WithBot.coe_le_coe] at hc
    linarith only [n0,hc]
  refine ⟨⟨U,hs,l,m,hm,y,z,w,t,h,?_,hc,k,?_⟩⟩
  · have t₁ : p.book.val P (-z) ≤ ↑(p.cost U) := by
      rw [p.book.neg]
      exact hc.trans (WithBot.coe_le_coe.mpr (sub_le_self _ n0.le))
    have f := p.book.add hd hs c.le t₁
    rw [h,add_neg_cancel_right] at f
    rw [p.flag_fee]
    exact f
  have g := (u.rescale hm).twice (k.neg.mono (by linarith only [n0,mul_nonneg n0.le ha] :
    log m - n ≤ log m + n*a))
  rw [h,add_comm y z,add_neg_cancel_right] at g
  exact g


end
end Ledger
