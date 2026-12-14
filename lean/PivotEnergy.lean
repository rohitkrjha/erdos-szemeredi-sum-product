import MonomialGrid
import WittGrading

/- A simultaneous auxiliary polynomial for systems of quadratic Witt substitutions.
Every successful substitution acquires a high power of its distinguished base slot. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace PivotEnergy
noncomputable section
open Classical Finset MvPolynomial SignedWeights WittGrading
open SlotCounts (Slot Expn Regular Z idx energy)
open Finsupp (weight)

variable {ι J K : Type} {p s L D b : ℕ} [Field K]
variable {x : Expn ι s}

abbrev Scalar (ι : Type) (s : ℕ) (K : Type) [Field K] := Poly (Slot ι s) K
abbrev Transform (ι : Type) (p s : ℕ) (K : Type) [Field K] :=
  ι → WP p (s+1) (Slot ι s) K

def deg (p : ℕ) : Slot ι s → ℤ := place (fun _ => 1) 0 p
def en (p : ℕ) : Slot ι s → ℤ := place (fun _ => 0) 1 p

lemma w_deg (p : ℕ) (x : Expn ι s) :
    weight (deg p) x = (weight (SlotCounts.wt p) x:ℤ) := by
  rw [← stat_nat]
  apply congrArg (fun u : Slot ι s → ℤ => weight u x)
  funext i
  simp [deg,place,SlotCounts.wt]

lemma w_en (p : ℕ) (x : Expn ι s) :
    weight (en p) x = (weight (energy p) x:ℤ) := by
  rw [← stat_nat]
  apply congrArg (fun u : Slot ι s → ℤ => weight u x)
  funext i
  simp [en,place,energy,SlotCounts.wt]

def score (g : ι) (Y : Finset ι) (i : ι) : ℤ :=
  (if i ∈ Y then 1 else 0) - (if i = g then 1 else 0)

def tax (p : ℕ) (g : ι) (Y : Finset ι) : Slot ι s → ℤ := place (score g Y) 0 p

variable [Fintype ι]
lemma w_stat (w : ι → ℤ) (x : Expn ι s) :
    weight (place w 0 p) x = ∑ i, w i * ((x (i,0):ℤ) + Z p i x) := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succ]
  simp only [place,Z,EnergySample.stat,SlotCounts.step,idx,nsmul_eq_mul,Fin.val_zero,
    zero_mul,add_zero,pow_zero,mul_one,Fin.val_succ,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,
    mul_add,mul_sum]
  congr 1
  · ring
  exact sum_congr rfl fun _ _ => by ring

lemma w_tax (g : ι) (Y : Finset ι) (x : Expn ι s) :
    weight (tax p g Y) x =
    (∑ i ∈ Y, ((x (i,0):ℤ) + Z p i x)) - ((x (g,0):ℤ) + Z p g x) := by
  rw [tax,w_stat]
  simp [score,sub_mul,sum_sub_distrib,ite_mul]

lemma force (g : ι) (Y : Finset ι) (hk : 8*b + 16 ≤ Y.card)
    (hr : Regular p D x) (ht : weight (tax p g Y) x ≤ 0) : b*D ≤ x (g,0) := by
  rw [w_tax,sub_nonpos] at ht
  have h : ∑ i ∈ Y, D ≤ ∑ i ∈ Y, 8*(x (i,0)+Z p i x) := by
    exact sum_le_sum fun i _ => (hr i).1.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  rw [sum_const,smul_eq_mul,← mul_sum] at h
  have hh : ∑ i ∈ Y, (x (i,0)+Z p i x) ≤ x (g,0) + Z p g x := by exact_mod_cast ht
  have := (Nat.mul_le_mul_right D hk).trans h
  have hb := (hr g).2
  nlinarith

structure Feasible (p b : ℕ) (g : ι) (Y : Finset ι) (T : Transform ι p s K) : Prop where
  length : 8*b + 16 ≤ Y.card
  first : ∀ i, Gr (deg p) 2 0 (T i)
  second : ∀ i, Gr (en p) 0 1 (T i)
  balance : ∀ i, Gr (tax p g Y) 0 0 (T i)

omit [Fintype ι] in
lemma twice {f : Scalar ι s K} {T : Transform ι p s K}
    (hf : Bound (deg p) (D:ℤ) f) (hT : ∀ i, Gr (deg p) 2 0 (T i)) :
    Bound (deg p) (2 * D) (subst T f) := by
  have h := hf.scale (a := 2) (by decide)
  have he : (fun i : Slot ι s => (2:ℤ) * deg p i) = place (fun _ => 2) 0 p := by
    ext i
    simp [deg,place]
  rw [he] at h
  exact substitute h hT

omit [Fintype ι] in
lemma bank {f : Scalar ι s K} {T : Transform ι p s K} {g : ι} {Y : Finset ι}
    (hT : ∀ i, Gr (tax p g Y) 0 0 (T i)) :
    Bound (tax p g Y) 0 (subst T f) := by
  have h : Bound (place (fun _ => 0) 0 p) 0 f :=
    Bound.by_var _ (fun _ => by simp [place])
  exact substitute h hT

variable [Fintype J]
theorem find_one (T : J → Transform ι p s K) (g : J → ι) (Y : J → Finset ι)
    (ht : ∀ j, Feasible p b (g j) (Y j) (T j))
    {U V : Finset (Expn ι s)}
    (hc : MonomialGrid.Choices ι s p D (Fintype.card J) U V L) :
    ∃ f : Scalar ι s K, f ≠ 0 ∧ Bound (deg p) ((3 * Fintype.card ι * D:ℕ):ℤ) f ∧
      ∀ j, X (g j,(0:Fin (s+1))) ^ (b*D) ∣ subst (T j) f := by
  obtain ⟨f,hf,hu,hv⟩ := MonomialGrid.eliminate U V
    (fun j => (subst (T j)).toLinearMap) hc.fewer
  have hd : Bound (deg p) ((3 * Fintype.card ι * D:ℕ):ℤ) f := by
    intro x hx
    rw [w_deg]
    exact Int.ofNat_le.mpr (hc.input x (hu hx)).1
  have he : Bound (en p) (L:ℤ) f := by
    intro x hx
    rw [w_en]
    exact Int.ofNat_le.mpr (hc.input x (hu hx)).2
  refine ⟨f,hf,hd,?_⟩
  intro j
  apply (power_dvd_iff ..).mpr
  intro x hx
  have h := (ht j)
  apply force _ _ h.length _ (bank h.balance x hx)
  refine hc.output x ?_ ?_ (hv j x hx)
  · have h₁ := twice hd h.first x hx
    rw [w_deg] at h₁
    rw [show 6 * Fintype.card ι * D = 2*(3 * Fintype.card ι * D) by ring]
    exact_mod_cast h₁
  have h₂ := substitute he h.second x hx
  rw [w_en] at h₂
  exact_mod_cast h₂
end
end PivotEnergy
