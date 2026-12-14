import SubsetShift
import WittTools

/- Quotient by the subgroup whose coefficients of step d
vanish in the first d Witt slots. We first undo the action of
the retained shift. Truncation then separates over subsets. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
namespace WittChart
noncomputable section
open Classical Finset SubsetShift WittTools

variable {ι A B : Type} [DecidableEq ι] [Fintype ι] [CommRing A] [CommRing B]
  {p n s k : ℕ} [Fact p.Prime]

abbrev Dim (ι : Type) [Fintype ι] := Fintype.card ι
abbrev RingAt (ι : Type) [Fintype ι] (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] :=
  W p (Dim ι + 1) A
abbrev GroupAt (ι : Type) [Fintype ι] (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] :=
  G ι (RingAt ι p A)
abbrev Slot (ι : Type) := ι ⊕ (Σ I : Finset ι, Fin (I.card+1))

def clear (h : GroupAt ι p A) :=
  (∀ i, base p (Dim ι) A (h.x i) = 0) ∧ ∀ I, Vanish (I.card+1) (h.z I)

omit [Fintype ι] in
lemma prod_null {S : Finset ι} {x : ι → W p n A} [CharP A p] (h : ∀ i, Vanish 1 (x i)) :
    Vanish S.card (∏ i ∈ S, x i) := by
  induction S using Finset.induction_on with
  | empty => simp [Vanish]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,prod_insert hi,mul_comm]
    exact ih.product (h i)

lemma single_null {x : W p (s+1) A} (h : base p s A x = 0) :
    Vanish 1 x := by
  intro i hi
  rw [show i = 0 from Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi))]
  exact h

omit [Fintype ι] in
lemma push_null [CharP A p] {z : Coef ι (W p (s+1) A)} {x : ι → W p (s+1) A}
    (hx : ∀ i, base p s A (x i) = 0)
    (hz : ∀ I, Vanish (I.card+1) (z I)) (I : Finset ι) :
    Vanish (I.card+1) (push x z I) := by
  apply sum_vanish
  intro J hJ
  have hv := (hz J).product (prod_null (S:=I \ J) (x:=x) (fun i => single_null (hx i)))
  have := card_sdiff_add_card_eq_card (mem_powerset.mp hJ)
  rwa [show J.card + 1 + (I \ J).card = I.card + 1 by omega] at hv

def shorten (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] (I : Finset ι) :
    RingAt ι p A →+* W p (I.card+1) A :=
  TruncatedWittVector.truncate (Nat.succ_le_succ (card_le_univ I))

omit [DecidableEq ι] in
lemma zero_iff {x : RingAt ι p A} {I : Finset ι} :
    shorten p A I x = 0 ↔ Vanish (I.card+1) x := by
  constructor
  · intro he j hj
    have eq := congrArg (fun v : W p (I.card+1) A => v.coeff (⟨j,hj⟩ : Fin (I.card+1))) he
    rw [shorten,TruncatedWittVector.coeff_truncate,TruncatedWittVector.coeff_zero] at eq
    exact eq
  intro hx
  apply TruncatedWittVector.ext
  intro j
  rw [shorten,TruncatedWittVector.coeff_truncate,TruncatedWittVector.coeff_zero]
  exact hx _ j.isLt

def liftBase (p s : ℕ) [Fact p.Prime] (a : ι → A) := fun i => digit p (s+1) 0 (a i)

def head (g : GroupAt ι p A) := fun i => base p (Dim ι) A (g.x i)
def low (g : GroupAt ι p A) := liftBase p (Dim ι) (head g)
def core (g : GroupAt ι p A) := push (-low g) g.z
def value (g : GroupAt ι p A) (I : Finset ι) := shorten p A I (core g I)
def project (g : GroupAt ι p A) : Slot ι → A :=
  Sum.elim (head g) (fun i => (value g i.1).coeff i.2)

omit [DecidableEq ι] in
lemma low_base (g : GroupAt ι p A) (i : ι) :
    base p (Dim ι) A (low g i) = head g i := by
  rw [low,liftBase,base_apply,coeff_digit]
  rfl

lemma invariant [CharP A p] (g : GroupAt ι p A) {h : GroupAt ι p A} (hh : clear h) :
    project (g*h) = project g := by
  have he : head (g*h) = head g := by
    funext i
    simp only [head,mul_x,Pi.add_apply,map_add,hh.1,add_zero]
  have hv : value (g*h) = value g := by
    funext I
    have ht : ∀ i, base p (Dim ι) A ((-low g + g.x) i) = 0 := by
      intro i
      simp only [Pi.add_apply,Pi.neg_apply,map_add,map_neg,low_base,head,neg_add_cancel]
    have hz := zero_iff.mpr (push_null ht hh.2 I)
    unfold value core
    rw [show low (g*h) = low g by rw [low,he]; rfl,mul_z,push_plus,← push_add,
      Pi.add_apply,map_add,hz,add_zero]
  funext i
  cases i <;> simp only [project,Sum.elim_inl,Sum.elim_inr,he,hv]

def fill (p : ℕ) [Fact p.Prime] (u : Slot ι → A) (I : Finset ι) : RingAt ι p A :=
  TruncatedWittVector.mk p (fun j => if hj : j.val < I.card+1 then
    u (.inr ⟨I,⟨j,hj⟩⟩) else 0)

def top (p : ℕ) [Fact p.Prime] (u : Slot ι → A) := liftBase p (Dim ι) (u ∘ Sum.inl)
def chart (p : ℕ) [Fact p.Prime] (u : Slot ι → A) : GroupAt ι p A :=
  ⟨top p u,push (top p u) (fill p u)⟩

lemma head_chart (p : ℕ) [Fact p.Prime] (u : Slot ι → A) :
    head (chart p u) = u ∘ Sum.inl := by
  funext i
  change base p (Dim ι) A (digit p (Dim ι + 1) 0 (u (.inl i))) = _
  rw [base_apply,coeff_digit]
  rfl

lemma core_chart (p : ℕ) [Fact p.Prime] (u : Slot ι → A) :
    core (chart p u) = fill p u := by
  rw [core,low,head_chart]
  change push (- top p u) (push (top p u) (fill p u)) = _
  rw [← push_add,neg_add_cancel,zero_push]

lemma project_chart (p : ℕ) [Fact p.Prime] (u : Slot ι → A) : project (chart p u) = u := by
  funext a
  rcases a with i|⟨I,j⟩
  · rw [project,Sum.elim_inl,head_chart]; rfl
  rw [project,Sum.elim_inr,value,core_chart,shorten,TruncatedWittVector.coeff_truncate,fill,
    TruncatedWittVector.coeff_mk]
  simp only [Fin.val_castLE,dite_eq_left j.isLt]

lemma fill_project (g : GroupAt ι p A) (I : Finset ι) :
    shorten p A I (fill p (project g) I) = value g I := by
  apply TruncatedWittVector.ext
  intro j
  rw [shorten,TruncatedWittVector.coeff_truncate,fill,TruncatedWittVector.coeff_mk]
  simp only [Fin.val_castLE,dite_eq_left j.isLt]
  rfl

lemma factor (g : GroupAt ι p A) :
    clear ((chart p (project g))⁻¹*g) := by
  have hx : (chart p (project g)).x = low g := rfl
  constructor
  · intro i
    simp only [mul_x,inv_x,hx,Pi.add_apply,Pi.neg_apply,map_add,map_neg,low_base,head,neg_add_cancel]
  intro I
  have hz : (chart p (project g)).z = push (low g) (fill p (project g)) := rfl
  apply zero_iff.mp
  rw [mul_z,inv_z,inv_x,hx,hz,← push_add,neg_add_cancel,zero_push,
    Pi.add_apply,Pi.neg_apply,map_add,map_neg,fill_project]
  exact neg_add_cancel _

lemma replace [CharP A p] (g h : GroupAt ι p A) :
    project (g*chart p (project h)) = project (g*h) := by
  have he := invariant (g * chart p (project h)) (factor h)
  rw [mul_assoc,mul_inv_cancel_left] at he
  exact he.symm

end
end WittChart
