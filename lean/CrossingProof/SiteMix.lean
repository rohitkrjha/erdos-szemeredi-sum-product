import CrossingProof.Alphabet

/- Chapter 8. §8.2. Mixing two assignments along a cut. The locality convention and rectangular equations follow OpenAI's polygon argument. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

abbrev Slice := ℕ → Bool

structure Space where
  el : Type
  [finite : Fintype el]
  mix : Slice → el → el → el
  mix_mix : ∀ s a b, mix s (mix s a b) (mix s b a) = a

attribute [instance] Space.finite

def Space.prod (X Y : Space) : Space :=
  ⟨X.el × Y.el,fun s x y => (X.mix s x.1 y.1,Y.mix s x.2 y.2),
    fun s x y => Prod.ext (X.mix_mix s x.1 y.1) (Y.mix_mix s x.2 y.2)⟩

def Space.atom (I : Type) [Fintype I] (k : ℕ) : Space :=
  ⟨I,fun s x y => if s k then x else y,fun s x y => by by_cases h : s k <;> simp [h]⟩

def Space.family {V : Type} (p : V → ℕ) (T : V → Type) [Fintype (∀ v, T v)] : Space :=
  ⟨∀ v, T v,fun s x y v => if s (p v) then x v else y v,
    fun s x y => by funext v; by_cases h : s (p v) <;> simp [h]⟩

def terminal (w s : ℕ) := Space.family (@Fin.val s) (fun _ => Msg w)
abbrev Joint (w s : ℕ) (X : Space) := (terminal w s).prod X

variable {X Y : Space} {I J : Type} {v : ℕ} {S : Slice}

def Preserves (u : X.el → Y.el) := ∀ s x y, u (X.mix s x y) = Y.mix s (u x) (u y)
def Local (v : ℕ) (u : X.el → I) := ∀ s x y, u (X.mix s x y) = if s v then u x else u y
def SeparableAt (s : Slice) (f : X.el → ℤ) :=
  ∀ x y, f (X.mix s x y) * f (X.mix s y x) = f x * f y
def Separable (f : X.el → ℤ) := ∀ s, SeparableAt s f

lemma Local.post {u : X.el → I} (h : Local v u) (g : I → J) :
    Local v (fun x => g (u x)) := by
  intro s x y
  beta_reduce
  rw [h,apply_ite g]

lemma Local.pull {u : Y.el → I} (h : Local v u) {f : X.el → Y.el} (a : Preserves f) :
    Local v (fun x => u (f x)) := by
  intro s x y
  beta_reduce
  rw [a,h]

lemma Local.pair {f : X.el → I} {g : X.el → J} (h : Local v f) (e : Local v g) :
    Local v (fun x => (f x,g x)) := by
  intro s x y
  beta_reduce
  rw [h,e]
  split <;> rfl

lemma Local.separable {f : X.el → ℤ} (h : Local v f) : Separable f := by
  intro s x y
  rw [h,h]
  split <;> first | rfl | exact mul_comm _ _

lemma Separable.mul {f g : X.el → ℤ} (h : Separable f) (e : Separable g) :
    Separable (fun x => f x * g x) := by
  intro s x y
  rw [mul_mul_mul_comm,h s,e s,mul_mul_mul_comm]

lemma Separable.pull {f : Y.el → ℤ} (h : Separable f) {u : X.el → Y.el} (e : Preserves u) :
    Separable (fun x => f (u x)) := by
  intro s x y
  beta_reduce
  rw [e,e,h s]

end SumProductProof.Patch

end

