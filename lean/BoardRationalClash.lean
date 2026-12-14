import BoardSinglePacket

/- The fixed ideal array is chosen first. A degree bound for
the packet format then fixes the strength of the local test. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace RationalClash
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement LocalStack Filter
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ ζ β Λ v)
variable {g t : ℝ} {m : ℕ} (s : ArrayBudget.Valid M₀ a k l r h n N m ζ β g t)

include s in
lemma conflict
    (hz : 0 < ζ) (hb : 0 ≤ β) (u : Data d g t m) : False := by
  obtain ⟨e,hev⟩ := d.packets
  let ω := max (2*t) (width (pads g t))
  have hz' := Tested.available ready.test ready.geom (temp_pos ω (1+e*n*2)) u.live
    (withinSet.inside (pads g t)) (arena d g t m)
  obtain ⟨z,hz'⟩ := eventually_atTop.1 hz'
  obtain ⟨p,hp',h,w,hw⟩ :=
    hev (max z (max (PacketVolume.panel d) (Nat.card (PacketVolume.Trial d m))))
  have hx := max_le_iff.mp hp'.le
  have hy := max_le_iff.mp hx.2
  have hP := hz' p hx.1 h.out
  have hd := PacketVolume.polynomial d w hw hy.1 hy.2
  exact SinglePacket.collision d w s u hz hb (le_max_left ..) (le_max_right ..)
    hd.1 hd.2 hP

end
end RationalClash
