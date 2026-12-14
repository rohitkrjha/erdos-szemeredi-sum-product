import RouteMoves
import RouteUniformLists

/- Expanding a uniform list of centers by a full dyadic step. -/
set_option autoImplicit false
set_option maxHeartbeats 940000
namespace MaskExpansion
noncomputable section
open Classical Finset SubsetShift SubsetBox SectionRoutes UniformLists RouteMoves
  DyadicPlan JetHeights

variable {ι : Type} [DecidableEq ι] [Fintype ι] {P : Budget} {L M r k j h z : ℕ}

lemma inhabited_mask (ι : Type) [DecidableEq ι] [Fintype ι] (h : 0 < L) :
    Nonempty (Mask ι L) :=
  Fintype.card_pos_iff.mp (by rw [size_mask]; exact pow_pos h _)

lemma sample_size (P : Budget) (hd : z ∣ P.q) : Fintype.card (Sample P z) = P.c*z*P.q := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,sq,← mul_assoc,mul_assoc,
    Nat.mul_div_cancel' hd]

lemma snd_copy (A B : Type) [Finite A] [Nonempty A] :
    Uniform (fun x : A × B => x.2) :=
  ⟨A,inferInstance,inferInstance,Equiv.prodComm _ _,fun _ => rfl⟩

lemma replace_center (hd : z ∣ P.q)
    (he : ∀ x : Mask ι L, Fits M 1 z (fun y => point x * y)) :
    Both P (fun w : (Sample P z × Mask ι L) × Mask ι M => point w.1.2 * point w.2)
      (fun w => point w.2) 0 (mismatch ι * (P.q/z)) := by
  have hr : Both P (fun w : Mask ι M × (Sample P z × Mask ι L) => point w.1)
      (fun w => point w.2.2 * point w.1) 0 (mismatch ι * (P.q/z)) :=
    stack (fun w => matched (he w.2) hd id)
  exact relabel (And.symm hr) (Equiv.prodComm _ _)

def chargeAll (ι : Type) [DecidableEq ι] [Fintype ι] (P : Budget) :=
  SubsetWords.length ι * charge ι P + mismatch ι

def copies (ι : Type) [DecidableEq ι] [Fintype ι] (c z L M : ℕ) :=
  c*z*L^exponent ι*M^exponent ι

omit [Fintype ι] in
lemma stack' {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [d : DecidableEq (I × J)] {a l : ℕ} {s t : I × J → G ι ℤ} (h : ∀ j,
    Both P (fun i => s (i,j)) (fun i => t (i,j)) a l) :
    Both P s t a l := by
  have he : d = instDecidableEqProd := Subsingleton.elim .. 
  rw [he]
  exact stack h

lemma expand (hs : Start ι P r) (hq : 2^(r+h) ∣ P.q)
    (hk : k < h) (hj : j < turns ι) :
    Road P (@point ι _ _ (side ι r k j)) (@point ι _ _ (side ι r k (j+1)))
      (copies ι P.c (divisor r k h) (side ι r k j) (side ι r k (j+1)) * P.q)
      (SubsetWords.length ι * tick ι P.c P.q r k h)
      (chargeAll ι P * (P.q/divisor r k h)) := by
  let z := divisor r k h
  let L := side ι r k j
  let M := side ι r k (j+1)
  have hd : z ∣ P.q := (DyadicPlan.divides r hk).trans hq
  have ha : Nonempty (Sample P z) := Fintype.card_pos_iff.mp
    (by rw [sample_size P hd]; exact Nat.mul_pos (Nat.mul_pos P.cpos (DyadicPlan.positive ..)) P.qpos)
  have hl : Nonempty (Mask ι L) := inhabited_mask _ (side_pos ..)
  have hm : Nonempty (Mask ι M) := inhabited_mask _ (side_pos ..)
  have he : Both P (fun w : (Sample P z × Mask ι L) × Mask ι M => point w.1.2)
      (fun w => point w.1.2 * point w.2) (SubsetWords.length ι * tick ι P.c P.q r k h)
      (SubsetWords.length ι * (charge ι P * (P.q/z))) := by
    apply stack'
    intro x
    have h' := across hs hq hk hj x
    unfold base at h'
    simpa only [mul_one] using h'
  have hf : Uniform (fun w : (Sample P z × Mask ι L) × Mask ι M => w.1.2) := fst_copy (snd_copy _ _) _
  have hu := glue he (replace_center hd (fun x => enter hs.pos hs.box h x))
  have ht := UniformLists.extend (x:=@point ι _ _ L) (y:=@point ι _ _ M)
    hf (snd_copy (Sample P z × Mask ι L) (Mask ι M)) hu
  have hcard : Fintype.card ((Sample P z × Mask ι L) × Mask ι M) = copies ι P.c z L M * P.q := by
    rw [Fintype.card_prod,Fintype.card_prod,sample_size P hd,size_mask,size_mask,copies]
    ring
  rw [hcard,add_zero] at ht
  rwa [chargeAll,add_mul,mul_assoc (SubsetWords.length ι)]

def copiesUpTo (ι : Type) [DecidableEq ι] [Fintype ι] (c r k h j : ℕ) :=
  (side ι r k 0)^exponent ι *
    ∏ i ∈ range j, copies ι c (divisor r k h) (side ι r k i) (side ι r k (i+1))

lemma within_cycle (hs : Start ι P r) (hq : 2^(r+h) ∣ P.q)
    (hk : k < h) (hj : j ≤ turns ι) :
    Road P (@point ι _ _ (side ι r k 0)) (@point ι _ _ (side ι r k j))
      (copiesUpTo ι P.c r k h j * P.q^j)
      (j * (SubsetWords.length ι * tick ι P.c P.q r k h))
      (j * (chargeAll ι P * (P.q/divisor r k h))) := by
  induction j with
  | zero =>
    have hl := inhabited_mask ι (side_pos ι r k 0)
    simpa only [copiesUpTo,prod_range_zero,mul_one,pow_zero,zero_mul,size_mask]
      using trivial_road (@point ι _ _ (side ι r k 0)) P
  | succ j ih =>
    have ht := UniformLists.compose (ih (Nat.le_of_succ_le hj)) (expand hs hq hk hj)
    rw [Nat.succ_mul,Nat.succ_mul]
    convert ht using 1
    unfold copiesUpTo
    rw [prod_range_succ,pow_succ]
    ring

def allCopies (ι : Type) [DecidableEq ι] [Fintype ι] (c r h k : ℕ) :=
  (side ι r 0 0)^exponent ι *
    ∏ i ∈ range k, copiesUpTo ι c r i h (turns ι)

lemma cycles (hs : Start ι P r) (hq : 2^(r+h) ∣ P.q) (hk : k ≤ h) :
    Road P (@point ι _ _ (side ι r 0 0)) (@point ι _ _ (side ι r k 0))
      (allCopies ι P.c r h k * P.q^(k*turns ι))
      (turns ι * SubsetWords.length ι * ∑ i ∈ range k, tick ι P.c P.q r i h)
      (turns ι * chargeAll ι P * ∑ i ∈ range k, P.q/divisor r i h) := by
  induction k with
  | zero =>
    have hl := inhabited_mask ι (side_pos ι r 0 0)
    simpa only [allCopies,prod_range_zero,mul_one,pow_zero,zero_mul,size_mask,sum_range_zero,mul_zero]
      using trivial_road (@point ι _ _ (side ι r 0 0)) P
  | succ k ih =>
    have h₁ := within_cycle hs hq hk le_rfl
    rw [side_cycle] at h₁
    have ht := UniformLists.compose (ih (Nat.le_of_succ_le hk)) h₁
    rw [sum_range_succ,sum_range_succ]
    convert ht using 1
    · unfold allCopies
      rw [prod_range_succ,Nat.succ_mul,pow_add]
      ring
    · ring
    · ring

end
end MaskExpansion
