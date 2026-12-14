import Ledger

/- A separable weight is characterized by invariance of the product on two
records under exchange of a single component. This definition commutes
with contraction and does not require choices of local bases. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace Ledger.Board
noncomputable section
open Classical
open Real (log exp)

variable {S X Y Z K K' J : Type} (B : Board S X) (C : Board S Y)

def replace (s : S) (x y : X) :=
  (B.choose x (fun t => if t = s then y else x)).choose

lemma part (s : S) (x y : X) : B.rel s (B.replace s x y) y := by
  have h := (B.choose x (fun t => if t = s then y else x)).choose_spec s
  simpa [replace] using h

lemma rest {s t : S} (h : t ≠ s) (x y : X) : B.rel t (B.replace s x y) x := by
  have hx := (B.choose x (fun b => if b = s then y else x)).choose_spec t
  simpa [replace,h] using hx

lemma reverse (s : S) (x y : X) : B.replace s (B.replace s x y) (B.replace s y x) = x := by
  apply B.detect
  intro t
  by_cases ht : t = s
  · subst t
    exact B.trans (B.part ..) (B.part ..)
  exact B.trans (B.rest ht ..) (B.rest ht ..)

def swap (s : S) : X × X ≃ X × X where
  toFun z := (B.replace s z.1 z.2,B.replace s z.2 z.1)
  invFun z := (B.replace s z.1 z.2,B.replace s z.2 z.1)
  left_inv _ := Prod.ext (B.reverse ..) (B.reverse ..)
  right_inv _ := Prod.ext (B.reverse ..) (B.reverse ..)

lemma replace_prod (s : S) (x y : X × Y) : (B.prod C).replace s x y =
    (B.replace s x.1 y.1,C.replace s x.2 y.2) := by
  apply (B.prod C).detect
  intro t
  by_cases ht : t = s
  · subst t
    exact (B.prod C).trans ((B.prod C).part ..) ((B.prod C).symm ⟨B.part ..,C.part ..⟩)
  exact (B.prod C).trans ((B.prod C).rest ht ..)
    ((B.prod C).symm ⟨B.rest ht ..,C.rest ht ..⟩)

def Pure [Mul K] (f : X → K) :=
  ∀ s x y, f x * f y = f (B.replace s x y) * f (B.replace s y x)

lemma pure_const [Mul K] (c : K) : B.Pure (fun _ => c) := fun _ _ _ => rfl

variable {B C}

lemma Local.rep {f : X → Y} (hf : B.Local C f) (s : S) (x y : X) :
    f (B.replace s x y) = C.replace s (f x) (f y) := by
  apply C.detect
  intro t
  by_cases h : t = s
  · subst t
    exact C.trans (hf _ (B.part ..)) (C.symm (C.part ..))
  exact C.trans (hf _ (B.rest h ..)) (C.symm (C.rest h ..))

lemma Pure.pull [Mul K] {f : X → K} (h : B.Pure f) {u : Y → X} (hu : C.Local B u) :
    C.Pure (fun y => f (u y)) := by
  intro s x y
  simpa only [hu.rep] using h s (u x) (u y)

lemma At.pure [CommMonoid K] {s : S} {f : X → K} (h : B.At s f) : B.Pure f := by
  intro t x y
  by_cases e : s = t
  · subst t
    rw [h _ _ (B.part s x y),h _ _ (B.part s y x),mul_comm]
  rw [h _ _ (B.rest e x y),h _ _ (B.rest e y x)]

lemma Pure.mul [CommMonoid K] {f g : X → K} (h : B.Pure f) (hg : B.Pure g) :
    B.Pure (fun x => f x * g x) := by
  intro s x y
  rw [mul_mul_mul_comm,h s x y,hg s x y,mul_mul_mul_comm]

lemma Pure.prod [CommMonoid K] {D : Finset J} {f : J → X → K}
    (h : ∀ i ∈ D, B.Pure (f i)) : B.Pure (fun x => ∏ i ∈ D, f i x) := by
  intro s x y
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi => h i hi s x y

lemma Pure.map [CommMonoid K] [CommMonoid K'] {f : X → K} (h : B.Pure f)
    {F : Type*} [FunLike F K K'] [MonoidHomClass F K K'] (g : F) :
    B.Pure (g ∘ f) := by
  intro s x y
  simp only [Function.comp_apply,← map_mul,h s x y]

lemma Pure.one [CommMonoidWithZero K] [DecidableEq X] {x : X} (B : Board S X) :
    B.Pure (fun a => if a = x then (1 : K) else 0) := by
  intro s y z
  have hx : y = x ∧ z = x ↔ B.replace s y z = x ∧ B.replace s z y = x := by
    have hh : B.replace s x x = x := by
      apply B.detect
      intro t
      by_cases e : t = s
      · subst t; exact B.part .. 
      exact B.rest e ..
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨hh,hh⟩
    rintro ⟨hy,hz⟩
    have a := B.reverse s y z
    have b := B.reverse s z y
    rw [hy,hz,hh] at a b
    exact ⟨a.symm,b.symm⟩
  simp only [ite_mul,one_mul,zero_mul,← ite_and,hx]

lemma Pure.contract [CommSemiring K] [Fintype Y] {f : X × Y → K}
    (h : (B.prod C).Pure f) : B.Pure (fun x => ∑ y, f (x,y)) := by
  intro s x y
  rw [Finset.sum_mul_sum,Finset.sum_mul_sum,← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (C.swap s) _ _ fun z => ?_
  simpa only [swap, Equiv.coe_fn_mk, replace_prod] using h s (x,z.1) (y,z.2)

end
end Ledger.Board
