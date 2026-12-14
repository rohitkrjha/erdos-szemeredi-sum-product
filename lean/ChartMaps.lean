import WittChart

/- The chart works over arbitrary coefficient rings. Its last
coordinate detects all the Witt slots of a central translation. -/
set_option autoImplicit false
set_option maxHeartbeats 1010000
namespace ChartMaps
noncomputable section
open Classical Finset SubsetShift WittTools WittChart

variable {ι A B R : Type} [DecidableEq ι] [Fintype ι] [CommRing A] [CommRing B] [CommRing R]
  {p n : ℕ} [Fact p.Prime]

def act (φ : A →+* B) : GroupAt ι p A →* GroupAt ι p B :=
  SubsetShift.map (change p (Dim ι + 1) φ)

def integral (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] :
    G ι ℤ →* GroupAt ι p A := SubsetShift.map (Int.castRingHom (RingAt ι p A))

lemma comp (φ : A →+* B) (ψ : B →+* R) (g : GroupAt ι p A) :
    act ψ (act φ g) = act (ψ.comp φ) g := by
  apply G.ext <;> funext i <;> apply TruncatedWittVector.ext <;> intro j <;> rfl

lemma integral_map (φ : A →+* B) (g : G ι ℤ) :
    act φ (integral p A g) = integral p B g := by
  apply G.ext <;> funext i <;> simp [act,integral,SubsetShift.map]

lemma act_move (φ : A →+* B) (i : Option ι) (t : RingAt ι p A) :
    act φ (move i t) = move i (change p (Dim ι+1) φ t) := map_move _ _ _

lemma integer_move (A : Type) [CommRing A] (p : ℕ) [Fact p.Prime] (i : Option ι) (t : ℤ) :
    integral p A (move i t) = move i (t:RingAt ι p A) :=
  map_move (Int.castRingHom (RingAt ι p A)) i t

lemma integer_middle (A : Type) [CommRing A] (p : ℕ) [Fact p.Prime] (ι : Type)
    [Fintype ι] [DecidableEq ι] (t : ℤ) :
    integral p A (middle (ι:=ι) t) = middle (t:RingAt ι p A) :=
  map_middle (Int.castRingHom (RingAt ι p A)) t

lemma act_chart (φ : A →+* B) (u : Slot ι → A) :
    act φ (chart p u) = chart p (φ ∘ u) := by
  have ht (i : ι) : change p (Dim ι+1) φ (top p u i) = top p (φ ∘ u) i :=
    change_digit _ _ _
  have hf (I : Finset ι) : change p (Dim ι+1) φ (fill p u I) = fill p (φ ∘ u) I := by
    apply TruncatedWittVector.ext
    intro j
    simp only [change_apply,fill,TruncatedWittVector.coeff_mk,Function.comp_apply]
    split <;> simp
  apply G.ext
  · exact funext ht
  funext I
  change change p (Dim ι+1) φ (push (top p u) (fill p u) I) = _
  simp only [push,map_sum,map_mul,map_prod,ht,hf]
  rfl

lemma act_core (φ : A →+* B) (g : GroupAt ι p A) (I : Finset ι) :
    core (act φ g) I = change p (Dim ι+1) φ (core g I) := by
  have ht (i : ι) : change p (Dim ι+1) φ (low g i) = low (act φ g) i :=
    change_digit _ _ _
  simp only [core,push,Pi.neg_apply,map_sum,map_mul,map_prod,map_neg,ht]
  rfl

lemma act_project (φ : A →+* B) (g : GroupAt ι p A) :
    project (act φ g) = φ ∘ project g := by
  funext j
  rcases j with i|⟨I,j⟩
  · rfl
  simp only [Function.comp_apply,project,Sum.elim_inr,value,shorten,
    TruncatedWittVector.coeff_truncate,act_core,change_apply]

def last (g : GroupAt ι p A) := core g univ

lemma act_last (φ : A →+* B) (g : GroupAt ι p A) :
    last (act φ g) = change p (Dim ι+1) φ (last g) := act_core .. 

lemma depend {g h : GroupAt ι p A} (he : project g = project h) : last g = last h := by
  apply TruncatedWittVector.ext
  intro j
  let x : Fin ((univ : Finset ι).card+1) := ⟨j,by rw [card_univ]; exact j.isLt⟩
  have hx := congrFun he (Sum.inr ⟨univ,x⟩)
  simp only [project,Sum.elim_inr,value,shorten,TruncatedWittVector.coeff_truncate] at hx
  exact hx

lemma center (g : GroupAt ι p A) (t : RingAt ι p A) :
    last (middle t * g) = t + last g := by
  have hl : low (middle t * g) = low g := by
    funext i
    simp only [low,liftBase,head,mul_x,middle,tr,zero_add]
  rw [last,core,hl,mul_z]
  change push (-low g) (unit univ t + push 0 g.z) univ = _
  rw [zero_push,push_plus,Pi.add_apply,push_unit,ite_eq_left (Subset.refl _),
    sdiff_self,show (⊥ : Finset ι) = ∅ from rfl,prod_empty,mul_one]
  rfl

lemma recover [CharP A p] (g h : GroupAt ι p A) (t : RingAt ι p A) :
    last (g⁻¹ * chart p (project (g * middle t * h))) = t + last h := by
  rw [depend (WittChart.replace _ _),mul_assoc,inv_mul_cancel_left,center]

lemma tiny (e : Option ι) {v : RingAt ι p A} (h : base p (Dim ι) A v = 0) :
    WittChart.clear (move e v) := by
  cases e with
  | none =>
    constructor
    · intro i; simp [move,tr]
    intro I
    by_cases he : I = ∅
    · subst I; simpa [move,tr,unit] using single_null h
    simp [move,tr,unit,he,Vanish]
  | some i =>
    constructor
    · intro j
      simp only [move,lin,unitX]
      split <;> simp [h]
    intro I; simp [move,lin,Vanish]

def root (ι : Type) [Fintype ι] (p : ℕ) [Fact p.Prime] (x : A) : RingAt ι p A :=
  digit p (Dim ι+1) 0 x

lemma root_base (ι : Type) [Fintype ι] (p : ℕ) [Fact p.Prime] (x : A) :
    base p (Dim ι) A (root ι p x) = x := by
  rw [base_apply,root,coeff_digit]
  rfl

def bend (g : GroupAt ι p A) (e : Option ι) (t : ℤ) (a : A) : GroupAt ι p A :=
  let h := move e (root ι p ((t:A)+a) - ((t:RingAt ι p A) + root ι p a))
  move e (root ι p a) * (h*g*h⁻¹)

lemma perturb [CharP A p] (g u : GroupAt ι p A) (e : Option ι) (t : ℤ) (a : A) :
    project (g * move e (root ι p ((t:A)+a)) * u) =
      project (g * move e (t:RingAt ι p A) * bend u e t a) := by
  let v : RingAt ι p A := root ι p ((t:A)+a) - ((t:RingAt ι p A) + root ι p a)
  have hv : base p (Dim ι) A v = 0 := by
    unfold v
    rw [map_sub,map_add,map_intCast,root_base,root_base,sub_self]
  let h := move e v
  have he : move e (root ι p ((t:A)+a)) = move e (t:RingAt ι p A) * move e (root ι p a) * h := by
    unfold h v
    rw [move_add,move_add,add_sub_cancel]
  rw [he,← invariant (g * move e (t:RingAt ι p A) * bend u e t a) (tiny e hv)]
  change _ = project (g * move e (t:RingAt ι p A) * (move e (root ι p a) * (h*u*h⁻¹))*h)
  simp only [mul_assoc,inv_mul_cancel,mul_one]

end
end ChartMaps
