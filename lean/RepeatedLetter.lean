import AvailableLetters

/- Chapter 7. Pass from one price-supported letter to a block of any number of repetitions. The same support and the same per-copy bound work at all lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1780000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}

lemma available_plenty {W : Menu R} {e : ℕ × Tile S}
    (h : Backed g W C (-32*w) w) (q : Available i W e) :
    ∃ A s k, Plenty g C w e A s k := by
  obtain ⟨hn,y,hy,le⟩ := q
  obtain ⟨U,hu,he,k,t⟩ := h.power e.1 y hy
  let V := e.2.read
  have hr : Tile.make V = e.2 := Tile.make_read _
  have z : (V.send i).Takes U := by
    rw [← Tile.make_le,← Tile.send_make,hr,hu]
    exact le
  let _ := Fintype.ofFinite U.X
  obtain ⟨D,v,c,p,hv,o⟩ := visible_map U V z
  obtain ⟨A,ha,hc,hd,hf,hk⟩ := fixed_costs U.x v D c
  refine ⟨2*A+rate D A,D.card,k,hn,fun l hl K hK => ?_⟩
  obtain ⟨L⟩ := t l
  have cost := extend_cost (l:=l) ha hn hK
  let W' := Pack.block V.B V.live l
  have hw : Tile.make W' = e.2^l := (Tile.block V.B V.live l).trans (congrArg (· ^ l) hr)
  refine ⟨Fin l → U.X,inferInstance,U.B.pow l,tpow U.x l,W',hw,
    ⟨slice (g:=g) (C:=C) (w:=w) (n:=e.1) L,D,repeatMap v l,c^l,A,p.pow l,
      repeat_local hv l,hl,Nat.le_mul_of_pos_right l hn,?_,
      (cost_pow hc l).trans (Real.exp_le_exp.mpr cost.2),?_,ha,cost.1,
      count_pow hd l,?_,repeat_size hk l⟩,rfl,L.small⟩
  · intro x
    rw [show w*(l*e.1) = l*(e.1*w) by ring]
    exact divisible_pow he l x
  · exact repeat_eq o l
  simpa only [mul_comm (l:ℝ)] using hf.tpow l

end Ledger.Lift

end

