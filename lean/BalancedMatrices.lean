import FreeLevels
import AdjacentLevels

/- Auxiliary spaces and integer matrices for one moving leg. The
real parameter c is unrestricted, including when the original alphabet
has a single element. -/
set_option autoImplicit false
set_option maxHeartbeats 790000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

structure Balance (I : Type) (d c : ℝ) where
  R : Type
  P : Type
  Q : Type
  [fr : Fintype R]
  [fp : Fintype P]
  [fq : Fintype Q]
  [nr : Nonempty R]
  [np : Nonempty P]
  [nq : Nonempty Q]
  plus : I → R → P → ℤ
  minus : I → R → Q → ℤ
  joint : ∀ i j r s,
    (∑ t, plus i r t * plus j s t) + (∑ t, minus j r t * minus i s t) =
      (if i = j then (1:ℤ) else 0) * wire R ℤ (r,s)
  upper : d * log (Nat.card P) ≤ d * log (Nat.card R) + c
  lower : d * log (Nat.card Q) ≤ d * log (Nat.card R) - c

attribute [instance] Balance.fr Balance.fp Balance.fq Balance.nr Balance.np Balance.nq

lemma balance_exists (I : Type) [Finite I] {d : ℝ} (hd : 0 < d) (c : ℝ) :
    Nonempty (Balance I d c) := by
  let _ := Fintype.ofFinite I
  obtain ⟨r,s,hr,hs,hn,ha,hb⟩ := adjacent_sizes (Fintype.card I) (Real.exp_pos (c/d))
  have hi : Fintype.card I ≤ Fintype.card (Fin (r+s)) := by rwa [Fintype.card_fin]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hi
  obtain ⟨u,v⟩ := level_logits hd hr hs ha hb
  let _ : Nonempty (Level (r+s) r) := level_live (by omega)
  let _ : Nonempty (Level (r+s) (r+1)) := level_live (by omega)
  let _ : Nonempty (Level (r+s) (r-1)) := level_live (by omega)
  refine ⟨⟨Level (r+s) r,Level (r+s) (r+1),Level (r+s) (r-1),
    fun i => Incidence.rise (e i),fun i => Incidence.fall (e i),?_,u,v⟩⟩
  intro i j a b
  simpa only [e.injective.eq_iff] using Incidence.adjacent (e i) (e j) a b


end
end Ledger
