import Interchange

/- Contraction by a product of local linear maps. A single output can
be read by a pullback, a weight and a hidden finite sum. -/
set_option autoImplicit false
set_option maxHeartbeats 805000
namespace Ledger.Board
noncomputable section
open Classical
open Real (log exp)

variable {S X Y Z I K F : Type} {B : Board S X} {C : Board S Y} {D : Board S Z}
variable [CommSemiring K]

def Res (B : Board S X) (T : X → K) (C : Board S Y) (U : Y → K) :=
  ∃ f : X × Y → K, (B.prod C).Pure f ∧ ∀ y, U y = ∑ᶠ x, T x * f (x,y)

lemma res_iff [Fintype X] (B : Board S X) (C : Board S Y) (T : X → K) (U : Y → K) :
    B.Res T C U ↔ ∃ f : X × Y → K, (B.prod C).Pure f ∧ ∀ y, U y = ∑ x, T x * f (x,y) := by
  simp only [Res,finsum_eq_sum_of_fintype]

lemma pure_eq [DecidableEq Y] {a b : X → Y} (ha : B.Local C a) (hb : B.Local C b) :
    B.Pure (fun x => if a x = b x then (1 : K) else 0) := by
  have step (s : S) (x y : X) (hx : a x = b x) (hy : a y = b y) :
      a (B.replace s x y) = b (B.replace s x y) := by rw [ha.rep,hb.rep,hx,hy]
  intro s x y
  have he : a x = b x ∧ a y = b y ↔ a (B.replace s x y) = b (B.replace s x y) ∧
      a (B.replace s y x) = b (B.replace s y x) := by
    constructor
    · exact fun h => ⟨step s _ _ h.1 h.2, step s _ _ h.2 h.1⟩
    rintro ⟨h,k⟩
    simpa only [B.reverse] using And.intro (step s _ _ h k) (step s _ _ k h)
  simp only [ite_mul,one_mul,zero_mul,← ite_and,he]

lemma res_pull_contract [Finite X] [Fintype Z] (t : X → K) {f : Y × Z → X} {g : Y × Z → K}
    (hf : (C.prod D).Local B f) (hg : (C.prod D).Pure g) :
    B.Res t C (fun y => ∑ z, t (f (y,z)) * g (y,z)) := by
  let _ := Fintype.ofFinite X
  let a : (X × Y) × Z → Y × Z := fun w => (w.1.2,w.2)
  have ha : ((B.prod C).prod D).Local (C.prod D) a :=
    fun _ _ _ h => ⟨h.1.2,h.2⟩
  rw [res_iff]
  refine ⟨_,((pure_eq (K:=K) (B:=(B.prod C).prod D) (C:=B) (a:=fun w : (X × Y) × Z => w.1.1) (b:=f ∘ a)
    (fun _ _ _ h => h.1.1) (fun s _ _ h => hf s (ha s h))).mul (hg.pull ha)).contract,?_⟩
  intro y
  simp only [Finset.mul_sum,Function.comp_apply,a,ite_mul,one_mul,zero_mul,mul_ite,mul_zero]
  conv_rhs => rw [Finset.sum_comm]
  simp

lemma res_pull_mul [Finite X] (t : X → K) {f : Y → X} {g : Y → K}
    (hf : C.Local B f) (hg : C.Pure g) :
    B.Res t C (fun y => t (f y) * g y) := by
  let _ := Fintype.ofFinite X
  rw [res_iff]
  refine ⟨_, (pure_eq (K:=K) (B:=B.prod C) (C:=B) (a:=Prod.fst) (b:=fun w => f w.2)
    (fun _ _ _ h => h.1) (fun s _ _ h => hf s h.2)).mul
      (hg.pull (u:=Prod.snd) fun _ _ _ h => h.2),?_⟩
  intro y
  simp [ite_mul,mul_ite]

lemma res_pull [Finite X] (t : X → K) {f : Y → X} (hf : C.Local B f) :
    B.Res t C (fun y => t (f y)) := by
  simpa using res_pull_mul t hf (C.pure_const (1:K))

lemma res_refl [Finite X] (B : Board S X) (t : X → K) : B.Res t B t :=
  res_pull t (f:=id) (fun _ _ _ h => h)

end
end Ledger.Board
