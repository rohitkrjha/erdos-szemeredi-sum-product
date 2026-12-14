import KeyDecomposition

/- A single even integral input with two weighted alternatives. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S X Y : Type} [Finite X] [Finite Y] {P : Board S X} {p : Tariff S}
  {x y z : X → ℤ} {a b c d : ℝ} {n m k : ℕ}
variable {D : Finset S} {T : Pack S}

structure Fork (p : Tariff S) (T : Pack S) where
  D : Finset S
  active : D.Nonempty
  covered : T.B.supp ⊆ D
  large : 3 ≤ p.cost T
  even : ∀ i, 2 ∣ T.x i
  m : ℕ
  pos : 0 < m
  E : T.X → ℤ
  Z : T.X → ℤ
  error : E ≠ 0
  main : Z ≠ 0
  split : (m:ℤ) • T.x = E + Z
  b : ℕ
  beta : ℝ
  gamma : ℝ
  paid : 0 ≤ beta
  damp : 0 ≤ gamma
  feeE : p.val T.B E ≤ ↑(p.cost T - 10 - p.tile (flag D) + beta)
  feeZ : p.val T.B Z ≤ ↑(p.cost T - 10 - p.tile (flag D) - beta*(b-1:ℝ))
  normE : Arch E (log m - 100 - gamma)
  normZ : Arch Z (log m - 100 + gamma*(b-1:ℝ))

omit [Finite X] in
lemma twice_live (hx : x ≠ 0) : (2:ℤ) • x ≠ 0 := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp hx
  exact Function.ne_iff.mpr ⟨i,mul_ne_zero (by norm_num) (show x i ≠ 0 from h)⟩

lemma Split.fork (u : Split p D n a) (hd : D.Nonempty)
    (hn : 3 ≤ (n:ℝ))
    (hc : 0 ≤ c) (hl : 10 + 2*p.tile (flag D) ≤ c) (hr : 10+p.tile (flag D)+c*(k-1:ℝ) ≤ n)
    (e : log 2 - n ≤ -100 - (n:ℝ)/2)
    (v : 2*log 2 + n*a ≤ -100 + (n:ℝ)/2*(k-1:ℝ)) :
    ∃ T : Pack S, Nonempty (Fork p T) := by
  let T := Pack.letter u.U.B (twice_live u.U.live)
  have b : p.cost T = p.cost u.U := by
    apply WithBot.coe_eq_coe.mp
    rw [← p.known T,← p.known u.U]
    exact p.scalar u.U.B u.U.x (by norm_num : (2:ℤ) ≠ 0)
  refine ⟨T,⟨⟨D,hd,u.covered,hn.trans (u.large.trans_eq b.symm),
    fun i => ⟨u.U.x i,rfl⟩,u.m,u.pos,(2:ℤ) • u.E,(2:ℤ) • u.Z,twice_live u.error,
    twice_live u.main,?_,k,c,(n:ℝ)/2,hc,by positivity,?_,?_,?_,?_⟩⟩⟩
  · change (u.m:ℤ) • ((2:ℤ) • u.U.x) = (2:ℤ) • u.E + (2:ℤ) • u.Z
    rw [smul_comm,u.split,smul_add]
  · change p.val u.U.B ((2:ℤ) • u.E) ≤ _
    rw [p.scalar _ _ (by norm_num : (2:ℤ) ≠ 0),b]
    exact u.feeE.trans (WithBot.coe_le_coe.mpr (by linarith only [hl]))
  · change p.val u.U.B ((2:ℤ) • u.Z) ≤ _
    rw [p.scalar _ _ (by norm_num : (2:ℤ) ≠ 0),b]
    exact u.feeZ.trans (WithBot.coe_le_coe.mpr (by linarith only [hr]))
  · have w := u.normE.rescale (by decide : 0 < (2:ℕ))
    push_cast at w
    exact w.mono (by linarith only [e])
  have w := u.normZ.rescale (by decide : 0 < (2:ℕ))
  push_cast at w
  exact w.mono (by linarith only [v])


end
end Ledger
