import SectionRoutes
import JetHeights

/- A conjugated change on the small mask is matched on both
sides of an interpolation step by the very same permutation. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace RouteMoves
noncomputable section
open Classical Finset SubsetShift SubsetBox SectionRoutes SmoothSections
  JetRecurrence JetTranslation DyadicPlan JetHeights

variable {ι : Type} [DecidableEq ι] [Fintype ι] {L r k j h a z : ℕ}
  {P : Budget} {t : ℤ}

def mismatch (ι : Type) [DecidableEq ι] [Fintype ι] := Fintype.card (Axis ι)*2

lemma matched {f : G ι ℤ → G ι ℤ} (hf : Fits L 1 z f) (hd : z ∣ P.q)
    (φ : G ι ℤ → G ι ℤ) :
    Both P (fun x : Mask ι L => φ (point x)) (fun x => φ (f (point x)))
      0 (mismatch ι * (P.q/z)) := by
  obtain ⟨σ,hσ⟩ := hf
  rw [mul_one,← mul_assoc] at hσ
  refine pairing σ _ (by_ratio hd hσ) ?_
  intro i hi
  simp only [mem_filter,mem_univ,true_and,ne_eq,not_not] at hi
  rw [hi]

abbrev Sample (P : Budget) (z : ℕ) := Index (P.c*z^2) (P.q/z)

def strip (P : Budget) (z : ℕ) (g : G ι ℤ) (i : Option ι) (t : ℤ) :=
  line (P.c*z^2) (P.q/z) g i t

omit [Fintype ι] in
lemma slide (hz : 0 < z) (hC : P.C ≤ z) (hd : z ∣ P.q)
    (hb : P.c*z^2 ≤ 2^a) (ht : t.natAbs ≤ 2^a) (g : G ι ℤ) (i : Option ι) :
    Route P (strip P z g i 0) (strip P z g i t) (fee P.c P.q z a)
      ((P.C+1)*(P.q/z)) := by
  refine ⟨_,pay hz hd hb ht,?_⟩
  intro K B V _ _ F hF u
  have eq (s : ℤ) : pre F u (strip P z g i s) =
      F ∘ line (P.c*z^2) (P.q/z) (u*g) i s := by
    funext j
    simp only [pre,strip,line,Function.comp_apply,mul_assoc]
  rw [eq,eq]
  exact sample hF P.qpos hz hC hd _ _ _

omit [Fintype ι] in
lemma two_slides (hz : 0 < z) (hC : P.C ≤ z) (hd : z ∣ P.q)
    (hb : P.c*z^2 ≤ 2^a) (ht : t.natAbs ≤ 2^a) (g : G ι ℤ) (i : Option ι) :
    Both P (strip P z g i 0) (strip P z g i t) (fee P.c P.q z a)
      ((P.C+1)*(P.q/z)) := by
  refine ⟨slide hz hC hd hb ht g i,?_⟩
  have eq (s : ℤ) : strip P z (g*move i t) i s = strip P z g i (s+t) := by
    funext j
    simp only [strip,line,mul_assoc,move_add]
    rw [add_comm t,add_assoc]
  have h' := slide hz hC hd hb (t:=-t) (by simpa using ht) (g*move i t) i
  rwa [eq,eq,zero_add,neg_add_cancel] at h'

def base (P : Budget) (z L : ℕ) (g : G ι ℤ) :=
  fun x : Sample P z × Mask ι L => point x.2 * g

def joined (P : Budget) (z L : ℕ) (g : G ι ℤ) (e : Option ι) (t : ℤ) :=
  fun x : Sample P z × Mask ι L => strip P z (point x.2 * g) e t x.1

lemma compare (hd : z ∣ P.q) {g : G ι ℤ} {e : Option ι}
    (hf : ∀ p : ℕ, p < P.c*z^2 →
      Fits L 1 z (fun u => u * (g * move e (p:ℤ) * g⁻¹))) (t : ℤ) :
    Both P (base P z L (g * move e t)) (joined P z L g e t)
      0 (mismatch ι * (P.q/z)) := by
  let w := Equiv.prodComm (Sample P z) (Mask ι L)
  suffices he : Both P (base P z L (g * move e t) ∘ w.symm)
      (joined P z L g e t ∘ w.symm) 0 (mismatch ι * (P.q/z)) by
    simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using relabel he w
  apply stack
  intro j
  have he : (fun x : Mask ι L => (joined P z L g e t ∘ w.symm) (x,j)) =
      fun x => point x * (g * move e (node j.1) * g⁻¹) * (g * move e t) := by
    funext x
    change point x * g * move e (node j.1+t) = _
    simp only [← move_add,mul_assoc,inv_mul_cancel_left]
  rw [he]
  exact matched (hf _ j.1.isLt) hd (fun v => v*(g*move e t))

def charge (ι : Type) [DecidableEq ι] [Fintype ι] (P : Budget) :=
  mismatch ι + (P.C+1) + mismatch ι

theorem through (hz : 0 < z) (hC : P.C ≤ z) (hd : z ∣ P.q)
    (hb : P.c*z^2 ≤ 2^a) (ht : t.natAbs ≤ 2^a) {g : G ι ℤ} {e : Option ι}
    (hf : ∀ p : ℕ, p < P.c*z^2 →
      Fits L 1 z (fun u => u * (g * move e (p:ℤ) * g⁻¹))) :
    Both P (base P z L g) (base P z L (g*move e t))
      (fee P.c P.q z a) (charge ι P * (P.q/z)) := by
  have m : Both P (joined P z L g e 0) (joined P z L g e t)
      (fee P.c P.q z a) ((P.C+1)*(P.q/z)) :=
    stack (fun x => two_slides hz hC hd hb ht (point x * g) e)
  have h' := glue (glue (compare hd hf 0) m) (And.symm (compare hd hf t))
  simpa only [move_zero,mul_one,zero_add,add_zero,charge,add_mul] using h'

structure Start (ι : Type) [Fintype ι] (P : Budget) (r : ℕ) : Prop where
  pos : 0 < r
  degree : P.c ≤ 2^r
  tolerance : P.C ≤ 2^r
  box : SubsetBounds.loss ι ≤ 2^r
  corner : price ι P.c ≤ 2^r

lemma across (hs : Start ι P r) (hq : 2^(r+h) ∣ P.q)
    (hk : k < h) (hj : j < turns ι) (x : Mask ι (side ι r k (j+1))) :
    Both P (base P (divisor r k h) (side ι r k j) (1 : G ι ℤ))
      (base P (divisor r k h) (side ι r k j) (point x))
      (SubsetWords.length ι * tick ι P.c P.q r k h)
      (SubsetWords.length ι * (charge ι P * (P.q/divisor r k h))) := by
  obtain ⟨F,h₀,h₁,hF⟩ := follow hs.pos hs.degree hs.corner h x
  rw [← h₀,← h₁]
  refine SectionRoutes.iterate (fun j' => base P (divisor r k h) (side ι r k j) (F j')) ?_
  intro n hn
  obtain ⟨i,t,ht,he,hf⟩ := hF n hn
  rw [he]
  have hz : P.C ≤ divisor r k h := hs.tolerance.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  exact through (DyadicPlan.positive _ _ _) hz ((divides r hk).trans hq)
    ((nodes_le ι hs.pos hs.degree _ _ _).trans (high ι _ _ hj)) (ht.trans (high ι _ _ hj)) hf

end
end RouteMoves
