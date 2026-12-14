import CrossingProof.RangeTest

/- Chapter 8. §8.5. Extend the local signed answer by zero on every malformed cable encoding. Recognition and the extended digit circuit have separate explicit gate counts. -/
set_option autoImplicit false
set_option maxHeartbeats 1130000
noncomputable section
open Classical
namespace SumProductProof.Codec

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

variable {c : Codec α} {d : Codec β} {f : α → β}

lemma Easy.injective (h : c.Easy w (d.ofFn f) k _root_.id) : Function.Injective f := by
  obtain ⟨u,_,eq⟩ := h.decoder
  exact fun a b e => c.inj (by rw [← eq,← eq,e])

lemma Fast.extend_digits (a : c.Fast w k) (z : d.Easy w c.src l f)
    (read : c.Easy w (d.ofFn f) 0 id) {g : α → ℤ} (h : Digits w c.src m g) :
    Digits w d.src ((d.len*l+(k+d.len*2+1))+m+0+1)
      (Function.extend f g (fun _ => 0)) := by
  have range := a.test_image z read
  obtain ⟨u,hu,e⟩ := read.decoder
  intro i
  obtain ⟨b,hb,t⟩ := (h i).extend_src
  have b' : Bit w d.src m (fun s => b (u s)) := by
    simpa only [Nat.mul_zero,zero_add] using hb.comp (c:=word _) hu
  refine (Bit.ite range b' (.const (k:=0) (Int.testBit 0 i))).congr fun s => ?_
  by_cases r : s ∈ Set.range f
  · obtain ⟨x,rfl⟩ := r
    simp only [Set.mem_range_self,ite_true,e,t,read.injective.extend_apply]
  rw [ite_eq_right r,Function.extend_apply' _ _ _ r]

end SumProductProof.Codec

end

