import CrossingProof.StarJoin
import CrossingProof.Shrink
import CrossingProof.RoundGain

/- Chapter 8. §8.3. Apply the recurrence to every valid sequence of choices. The same power bounds the volume of every part and the contribution of genus. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator

open Finset
variable {V I : Type} [DecidableEq I] [Fintype V] [Fintype I] {G : Map V} {p n : V → I} {Q : ℕ} {f : I → I}

theorem iterates (G : Map V) (n : V → I) (hn : Function.Injective n)
    (p : ℕ → V → I) (p0 : p 0 = n) {b r Q a K}
    (step : ∀ t < r, ∃ f, Step G (p t) Q f ∧ p (t+1) = fun v => f (p t v))
    (ha : 2*a ≤ Q) (hb : 8*a ≤ 2^b) (hr : 100*b ≤ r)
    (size : 65^r * (Q*4+1) ≤ K) : Cut G n (p r) a K := by
  have ok (t) (ht : t ≤ r) :
      Led G n (p t) ∧ ∀ i, load G (p t) Q i ≤ 65^t * (Q*4+1) := by
    induction t with
    | zero =>
      rw [p0,pow_zero,one_mul]
      exact ⟨Led.base G n hn,load_singleton G n hn Q⟩
    | succ t ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      obtain ⟨f,hf,e⟩ := step t ht
      rw [e,pow_succ',mul_assoc]
      exact ⟨hf.led a,fun i => (hf.load_le i).trans (Nat.mul_le_mul_left _ (b i))⟩
  have cap (t) (ht : t ≤ r) (i) : load G (p t) Q i ≤ K :=
    ((ok t ht).2 i).trans ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) ht)).trans size)
  have fin := (ok r le_rfl).1
  refine ⟨fin.part,fin.leader,fun i => ?_,fun k hk => ?_⟩
  · rw [← vol_card]
    exact (Nat.le_add_left ..).trans (cap r le_rfl i)
  apply shrink (fun t => G.cross (p t)) ha hb hr (G.cross_le _)
  intro t ht
  obtain ⟨f,hf,e⟩ := step t ht
  rw [e]
  have one := hf.progress (ok t ht.le).1.part (cap t ht.le) hk
  omega

end SumProductProof.Separator

end

