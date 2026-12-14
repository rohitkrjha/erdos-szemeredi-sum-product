import SubsetBounds
import IntegerMasks
import Mathlib.Data.Fintype.Sum

/- Honest finite permutations for the mask changes and uniform
bounds on how many points need to be discarded. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace SubsetBox
noncomputable section
open Classical Finset SubsetShift SubsetWords SubsetBounds IntegerMasks

variable {ι : Type} [DecidableEq ι] [Fintype ι] {L M a b : ℕ} {g h : G ι ℤ}
abbrev Axis (ι : Type) := ι ⊕ Finset ι

def order (i : Axis ι) := Sum.elim (fun _ => 0) Finset.card i
def sides (L : ℕ) (i : Axis ι) := L * L^order i
def scale (M L : ℕ) (i : Axis ι) := M * L^order i

def coords (ι : Type) : G ι ℤ ≃ (Axis ι → ℤ) where
  toFun v := Sum.elim v.x v.z
  invFun f := ⟨fun i => f (.inl i), fun I => f (.inr I)⟩
  left_inv _ := rfl
  right_inv f := by funext i; cases i <;> rfl

abbrev Mask (ι : Type) [Fintype ι] [DecidableEq ι] (L : ℕ) :=
  ↥(box (α:=Axis ι) (sides L))

def point (x : Mask ι L) := (coords ι).symm x.val

lemma on_mask (x : Mask ι L) : Near L L (point x) := by
  constructor
  · intro i
    have h := IntegerMasks.mem.mp x.property (.inl i)
    simp [sides,order] at h
    change (x.val (.inl i)).natAbs ≤ L
    omega
  · intro I
    have h := IntegerMasks.mem.mp x.property (.inr I)
    change 0 ≤ x.val (.inr I) ∧ x.val (.inr I) < ((L*L^I.card:ℕ):ℤ) at h
    change (x.val (.inr I)).natAbs ≤ _
    omega

def exponent (ι : Type) [Fintype ι] := ∑ i : Axis ι, (order i + 1)

lemma size_mask (ι : Type) [DecidableEq ι] [Fintype ι] (L : ℕ) :
    Fintype.card (Mask ι L) = L^exponent ι := by
  unfold Mask
  rw [Fintype.card_coe,IntegerMasks.size,exponent,← Finset.prod_pow_eq_pow_sum]
  simp_rw [sides,pow_succ']

lemma path (hL : 0 < L) (x : Mask ι L) :
    ∃ F : ℕ → G ι ℤ, F 0 = 1 ∧ F (SubsetWords.length ι) = point x ∧
      ∀ k, ∃ (i : Option ι) (t : ℤ), t.natAbs ≤ L ∧ F (k+1) = F k * move i t := by
  refine steps (reach hL _ (on_mask x).x ?_)
  intro I
  have h := IntegerMasks.mem.mp x.property (.inr I)
  change 0 ≤ x.val (.inr I) ∧ x.val (.inr I) < ((L*L^I.card:ℕ):ℤ) at h
  change 0 ≤ x.val (.inr I) ∧ (x.val (.inr I)).toNat < _
  rw [pow_succ']
  omega

def Fits (L a b : ℕ) (f : G ι ℤ → G ι ℤ) : Prop :=
  ∃ σ : Equiv.Perm (Mask ι L),
    #{x | point (σ x) ≠ f (point x)} * b ≤
      Fintype.card (Axis ι) * (2*a*Fintype.card (Mask ι L))

lemma match_map (f : G ι ℤ → G ι ℤ) (hf : Function.Injective f)
    (hm : M*b ≤ a*L)
    (hx : ∀ g, Near L L g → ∀ i, ((f g).x i - g.x i).natAbs ≤ M)
    (hz : ∀ g, Near L L g → ∀ I, ((f g).z I - g.z I).natAbs ≤ M*L^I.card) :
    Fits L a b f := by
  let F := (coords ι) ∘ f ∘ (coords ι).symm
  have hi := (coords ι).injective.comp (hf.comp (coords ι).symm.injective)
  have hb : ∀ i : Axis ι, scale M L i * b ≤ a * sides L i := by
    intro i
    rw [scale,sides,mul_right_comm]
    exact (Nat.mul_le_mul_right _ hm).trans_eq (mul_assoc a L _)
  have h : ∀ x ∈ box (sides (ι:=ι) L), ∀ i, (F x i-x i).natAbs ≤ scale M L i := by
    intro x hx' i
    have hh := on_mask (L:=L) (ι:=ι) ⟨x,hx'⟩
    cases i with
    | inl j =>
      rw [show scale M L (.inl j : Axis ι) = M by simp [scale,order]]
      exact hx _ hh j
    | inr J => exact hz _ hh J
  obtain ⟨σ,hσ⟩ := translate hb F hi h
  refine ⟨σ,?_⟩
  have hs (x : Mask ι L) : point (σ x) ≠ f (point x) ↔ (σ x).val ≠ F x.val := by
    rw [← (coords ι).injective.ne_iff]
    simp [point,F]
  have he : ({x | point (σ x) ≠ f (point x)} : Finset (Mask ι L)) =
      ({x | (σ x).val ≠ F x.val} : Finset (Mask ι L)) := by
    ext x; simp only [mem_filter,hs]
  rw [he]
  simpa only [Mask,Fintype.card_coe] using hσ

omit [DecidableEq ι] in
lemma scale_bound (I : Finset ι) :
    2^I.card * M * L^I.card ≤ loss ι * M * L^I.card := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (card_le_univ I)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (h.trans (Nat.le_add_right _ _)))

lemma right_move (hh : Near M L h) (hm : loss ι*M*b ≤ a*L) :
    Fits L a b (fun g => g*h) := by
  apply match_map _ (mul_left_injective _) hm
  · intro g _ i
    simp only [mul_x,Pi.add_apply,add_sub_cancel_left]
    exact (hh.x i).trans (Nat.le_mul_of_pos_left M (one_le_loss ι))
  intro g hg I
  simp only [mul_z,Pi.add_apply,add_sub_cancel_left]
  exact (SubsetBounds.right hg hh I).trans (scale_bound I)

lemma left_move (hh : Near M L h) (hm : M ≤ L) (hr : loss ι*M*b ≤ a*L) :
    Fits L a b (fun g => h*g) := by
  apply match_map _ (mul_right_injective _) hr
  · intro g _ i
    simp only [mul_x,Pi.add_apply,add_sub_cancel_right]
    exact (hh.x i).trans (Nat.le_mul_of_pos_left M (one_le_loss ι))
  intro g hg I
  rw [mul_z,Pi.add_apply,add_sub_assoc]
  refine (Int.natAbs_add_le _ _).trans ((Nat.add_le_add (hh.z I)
    (SubsetBounds.left hg hh hm I)).trans ?_)
  have h' := Nat.pow_le_pow_right (by decide : 0 < 2) (card_le_univ I)
  rw [loss,add_mul,add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide))))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h'))

omit [DecidableEq ι] in
lemma narrow {u : ℕ} (hu : 0 < u) (hg : Near M (u*L) g) :
    Near (M*u^Fintype.card ι) L g := by
  constructor
  · intro i
    exact (hg.x i).trans (Nat.le_mul_of_pos_right _ (pow_pos hu _))
  intro I
  refine (hg.z I).trans ?_
  rw [mul_pow,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu (card_le_univ _)))

def radius (ι : Type) [Fintype ι] (u m : ℕ) :=
  loss ι * (loss ι * m * ((SubsetWords.length ι + 1)*u)^Fintype.card ι)

theorem expanded_step {u m : ℕ} (hu : 0 < u) (hm : m ≤ u*L)
    (hr : radius ι u m * b ≤ a*L)
    {F : ℕ → G ι ℤ} (h0 : F 0 = 1)
    (h : ∀ k, ∃ (i : Option ι) (t : ℤ), t.natAbs ≤ u*L ∧ F (k+1) = F k * move i t)
    {k : ℕ} (hk : k ≤ SubsetWords.length ι)
    (i : Option ι) {j : ℤ} (hj : j.natAbs ≤ m) :
    Fits L a b (fun x => x * (F k * move i j * (F k)⁻¹)) := by
  have hk' := Nat.mul_le_mul_right (u*L) (hk.trans (Nat.le_succ _))
  have hg := larger (path_bound h0 h k) hk' hk'
  have hm' := hm.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos (SubsetWords.length ι)))
  have hc := conjugate hg (letter i hj) hm'
  rw [← mul_assoc] at hc
  exact right_move (narrow (Nat.mul_pos (Nat.succ_pos _) hu) hc) hr

theorem from_small {T : ℕ} (hlt : L ≤ T)
    (hr : loss ι * L * b ≤ a*T) (x : Mask ι L) :
    Fits T a b (fun g => point x*g) :=
  left_move (larger (on_mask x) le_rfl hlt) hlt hr

theorem shift {j : ℤ} (hL : 0 < L) (hr : loss ι * j.natAbs * b ≤ a*L) :
    Fits L a b (fun g : G ι ℤ => g * middle j) := by
  apply right_move _ hr
  constructor
  · simp [middle,tr]
  intro I
  by_cases h : I = univ
  · subst I
    rw [show (middle (ι:=ι) j).z univ = j by simp [middle,tr,unit]]
    exact Nat.le_mul_of_pos_right _ (pow_pos hL _)
  simp [middle,tr,unit,h]

end
end SubsetBox
