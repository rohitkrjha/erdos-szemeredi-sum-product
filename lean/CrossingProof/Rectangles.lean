import CrossingProof.SiteMix

/- Chapter 8. §8.2. Rectangles survive a compatible constraint and summation over hidden assignments. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

variable {X Y : Space} {I J : Type} {v : ℕ} {S : Slice}

lemma SeparableAt.mask {f : X.el → ℤ} (h : SeparableAt S f)
    (P : X.el → Prop) [DecidablePred P] (a : ∀ {x y}, P x → P y → P (X.mix S x y)) :
    SeparableAt S (fun x => if P x then f x else 0) := by
  intro x y
  have e : (P (X.mix S x y) ∧ P (X.mix S y x)) ↔ P x ∧ P y := by
    constructor
    · rintro ⟨u,v⟩
      exact ⟨X.mix_mix S x y ▸ a u v,X.mix_mix S y x ▸ a v u⟩
    exact fun ⟨u,v⟩ => ⟨a u v,a v u⟩
  beta_reduce
  simp only [ite_mul,zero_mul]
  simp only [mul_ite,mul_zero,← ite_and,e,h x y]

lemma SeparableAt.trace {g : (X.prod Y).el → ℤ} (h : SeparableAt S g) :
    SeparableAt S (fun x : X.el => ∑ y : Y.el, g (x,y)) := by
  intro x y
  let r (a : Y.el × Y.el) := (Y.mix S a.1 a.2,Y.mix S a.2 a.1)
  have e : Function.Involutive r := by
    intro a
    exact Prod.ext (Y.mix_mix S a.1 a.2) (Y.mix_mix S a.2 a.1)
  beta_reduce
  rw [Finset.sum_mul_sum,Finset.sum_mul_sum,← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  symm
  exact Fintype.sum_equiv (e.toPerm r) _ _ (fun a => (h (x,a.1) (y,a.2)).symm)

def Stable (P : X.el → Prop) := ∀ s, ∀ {x y}, P x → P y → P (X.mix s x y)

lemma Stable.and {P Q : X.el → Prop} (h : Stable P) (k : Stable Q) :
    Stable (fun x => P x ∧ Q x) :=
  fun s _ _ x y => ⟨h s x.1 y.1,k s x.2 y.2⟩

lemma Local.test {f : X.el → I} (h : Local v f) (P : I → Prop) :
    Stable (fun x => P (f x)) := by
  intro s x y a b
  rw [h]
  split <;> assumption

end SumProductProof.Patch

end

