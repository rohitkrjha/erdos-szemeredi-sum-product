import CrossingProof.NetSort

/- Chapter 8. §8.5. Realize compare-exchange by one comparison, a choice of direction from address bits and a multiplexer. Checking sorted order compares the original array to the unique final output. -/
set_option autoImplicit false
set_option maxHeartbeats 1460000
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec Bitonic
variable {s : Scale} {α σ : Type} {b h k w l : ℕ} {D : Signals σ}

variable {p : σ → s.pid}

lemma smaller_bit (a : s.pidCodec.Easy w D k p) (i : Pos h) (x : Layer (s.L+h)) :
    Bit w D (k+1+k+1) (fun t => smaller x (slot s h (p t,i))) := by
  have b : Bit w D (k+1) (fun t => rising x.mode (slot s h (p t,i))) := by
    rcases x with ⟨j,d|d⟩
    · exact .const d
    · exact (bit_slot a i d.val).not
  exact b.map₂ (bit_slot a i x.axis.val) (· ^^ ·)

variable [LinearOrder α] {c : Codec α}

lemma sorter_quick (a : s.pidCodec.Easy w D k p)
    (le : ∀ x y, c.Easy w D k x → c.Easy w D k y → Test w D l (fun t => x t ≤ y t)) :
    (sorter (s.L+h) α).Quick c w D p k (4*k+l+4) := by
  intro m i x y f g
  let r := (layers (s.L+h)).get m
  have pick := (smaller_bit a i r).test.iff (le x y f g)
  refine ((Easy.ite pick f g).mono (by omega)).congr ?_
  intro t
  change _ = Bitonic.choose (smaller r (slot s h (p t,i))) (x t) (y t)
  cases _e : smaller r (slot s h (p t,i)) <;> by_cases u : x t ≤ y t
  · simp [Bitonic.choose,u]
  · simp [Bitonic.choose,u,max_eq_left (not_le.mp u).le]
  · simp [Bitonic.choose,u]
  · simp [Bitonic.choose,u,min_eq_right (not_le.mp u).le]

lemma test_sorted {x : σ → Block h α} {z : σ → Dir s → (sorter (s.L+h) α).Trace}
    (upd : (sorter (s.L+h) α).Quick c w D p k l)
    (a : (blockCodec h c).Easy w D k x)
    (y : ∀ d, ((sorter (s.L+h) α).traceCodec c).Easy w D k (fun t => z t d)) :
    Test w D ((sorter (s.L+h) α).cost c k l + 2^h*(c.len*(k+k+2)+1)+1)
      (fun t => CheckSorted (p t) (x t) (z t)) :=
  (Net.test _ upd a y).and (test_all_fin fun i =>
    (((y none).apply (Fin.last _)).apply i).eq (a.apply i))

end SumProductProof.Host

end

