import SampleTangents

/- Bounded degree testing by sums of independent transforms of a finite rational sample. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
namespace TransformedGrid
noncomputable section
open Classical Finset MvPolynomial DegreeCalculus PolynomialSamples SampleTangents

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
abbrev Maps (ι : Type) := ι → Vec ι →ₗ[ℚ] Vec ι
variable {T : Maps ι} {p : MvPolynomial ι ℚ} {u : Vec ι → Vec ι}
variable {X Y Z : Finset (Vec ι)} {f g : ι → Vec ι}

def grid (T : Maps ι) (f : ι → Vec ι) := ∑ i, T i (f i)
def freeze (T : Maps ι) (f : ι → Vec ι) (i : ι) := ∑ j ∈ univ.erase i, T j (f j)
def cross (T : Maps ι) (u : Vec ι → Vec ι) (f : ι → Vec ι) : Matrix ι ι ℚ :=
  Matrix.of (fun i => T i (u (f i)))

def Good (T : Maps ι) := ∀ v ≠ 0, (Matrix.of (fun i => T i v)).det ≠ 0

lemma add_frozen (T : Maps ι) (f : ι → Vec ι) (i : ι) :
    freeze T f i + T i (f i) = grid T f :=
  univ.sum_erase_add (fun j => T j (f j)) (mem_univ i)

lemma update_grid (T : Maps ι) (f : ι → Vec ι) (i : ι) (x : Vec ι) :
    freeze T f i + T i x = grid T (Function.update f i x) := by
  rw [← add_frozen _ _ i,Function.update_self]
  congr 1
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

lemma restrict_eval (T : Maps ι) (f : ι → Vec ι) (i : ι) (x : Vec ι) (p : MvPolynomial ι ℚ) :
    eval x (aeval (affine (T i) (freeze T f i)) p) =
    eval (grid T (Function.update f i x)) p := by
  rw [evaluate,affine_eval,update_grid]

lemma restrict_degree (T : Maps ι) (f : ι → Vec ι) (i : ι) (hp : p.totalDegree ≤ B) :
    (aeval (affine (T i) (freeze T f i)) p).totalDegree ≤ B := by
  simpa using subst_degree (affine_degree (T i) (freeze T f i)) hp

def rowForm (T : Maps ι) (u : Vec ι → Vec ι) (g : ι → Vec ι) (i : ι) :
    Module.Dual ℚ (Vec ι) :=
  (Matrix.detRowAlternating.toMultilinearMap.toLinearMap
    (fun j => T j (u (g j))) i).comp (T i)

lemma rowForm_apply (T : Maps ι) (u : Vec ι → Vec ι) (g : ι → Vec ι) (i : ι) (x : Vec ι) :
    rowForm T u g i (u x) = (cross T u (Function.update g i x)).det := by
  rw [rowForm,LinearMap.comp_apply,MultilinearMap.toLinearMap_apply]
  have he : Function.update (fun j => T j (u (g j))) i (T i (u x)) =
      fun j => T j (u (Function.update g i x j)) := by
    funext j
    by_cases h : j = i
    · simp [h]
    simp [Function.update_of_ne h]
  rw [he]
  rfl

omit [Fintype ι] in
lemma update_mem {i : ι} {x : Vec ι} (hf : ∀ j, f j ∈ X) (hx : x ∈ X) :
    ∀ j, Function.update f i x j ∈ X := by
  intro j
  by_cases h : j = i
  · rwa [h,Function.update_self]
  rw [Function.update_of_ne h]
  exact hf j

lemma merge (h : PolynomialSamples.Dense Z u B) (hp : p.totalDegree ≤ B)
    (s : Finset ι) (hf : ∀ i, f i ∈ Z) (hg : ∀ i, g i ∈ Z)
    (hp' : eval (grid T f) p ≠ 0) (hg' : (cross T u g).det ≠ 0)
    (he : ∀ i ∉ s, f i = g i) :
    ∃ a : ι → Vec ι, (∀ i, a i ∈ Z) ∧ eval (grid T a) p ≠ 0 ∧ (cross T u a).det ≠ 0 := by
  induction s using Finset.induction_on generalizing f g with
  | empty =>
    have hh : f = g := funext fun i => he i (notMem_empty _)
    exact ⟨f,hf,hp',hh.symm ▸ hg'⟩
  | @insert i s hi ih =>
    obtain ⟨x,hx,hp1,hg1⟩ := h.both (restrict_degree T f i hp) (rowForm T u g i)
      (hf i) (hg i) (by rw [restrict_eval,Function.update_eq_self]; exact hp')
      (by rw [rowForm_apply,Function.update_eq_self]; exact hg')
    rw [restrict_eval] at hp1
    rw [rowForm_apply] at hg1
    apply ih (update_mem hf hx) (update_mem hg hx) hp1 hg1
    intro j hj
    by_cases hn : j = i
    · simp [hn]
    rw [Function.update_of_ne hn,Function.update_of_ne hn]
    exact he j (by simp [hn,hj])

lemma vanish_gradient (hp : p.totalDegree ≤ B)
    (ht : ∀ x ∈ Y, Tangent Y B x (u x))
    (hz : ∀ a, (∀ i, a i ∈ Y) → eval (grid T a) p = 0)
    (hf : ∀ i, f i ∈ Y) (hd : (cross T u f).det ≠ 0) :
    grad p (grid T f) = 0 := by
  apply kernel hd
  intro i
  have hh := (ht (f i) (hf i)).2 _ (restrict_degree T f i hp)
    (fun x hx => by rw [restrict_eval]; exact hz _ (update_mem hf hx))
  rw [affine_rule,add_frozen] at hh
  exact hh

def Tests (B : ℕ) (T : Maps ι) (X : Finset (Vec ι)) :=
  ∀ p : MvPolynomial ι ℚ, p.totalDegree ≤ B →
  (∀ f, (∀ i, f i ∈ X) → eval (grid T f) p = 0) → p = 0

theorem large_tests (ι : Type) [Fintype ι] [DecidableEq ι] (B : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ X : Finset (Vec ι), N ≤ X.card → ∀ T : Maps ι, Good T → Tests B T X := by
  induction B with
  | zero =>
    refine ⟨1,by decide,?_⟩
    intro X hX T _ p hp hz
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hX
    have h := hz (fun _ => x) (fun _ => hx)
    have he := totalDegree_eq_zero_iff_eq_C.mp (by omega : p.totalDegree = 0)
    rw [he,eval_C] at h
    rw [he,h,map_zero]
  | succ B ih =>
    obtain ⟨N,hn,ih⟩ := ih
    let D := Fintype.card ι * (B+1)
    let M := 2 + loss ι B * N
    have hm : 0 < M := by unfold M; omega
    refine ⟨loss ι D * M,by unfold loss; positivity,?_⟩
    intro X hX T hT p hp hz
    obtain ⟨Y,hy,hc,h₀⟩ := choose_dense X (fun _ => 0) hm hX
    have ht (x : Vec ι) : ∃ v, x ∈ Y → Tangent Y (B+1) x v := by
      by_cases hx : x ∈ Y
      · obtain ⟨v,hv⟩ := tangent h₀ (by unfold M at hc; omega) hx
        exact ⟨v,fun _ => hv⟩
      exact ⟨0,fun h => False.elim (hx h)⟩
    choose u hu using ht
    obtain ⟨Z,hzy,hzN,h₁⟩ := choose_dense Y u hn
      (show loss ι B * N ≤ Y.card by unfold M at hc; omega)
    obtain ⟨z,hz'⟩ := card_pos.mp (hn.trans_le hzN)
    have hv := hz (fun _ => z) (fun _ => hy (hzy hz'))
    have hd (i : ι) : pderiv i p = 0 := by
      have he : (pderiv i p).totalDegree ≤ B := partial_degree i hp
      apply ih Z hzN T hT _ he
      intro f hf
      by_contra hno
      obtain ⟨a,ha,hnz,hd⟩ := merge h₁ he univ hf (g := fun _ => z) (fun _ => hz')
        hno (hT (u z) (hu z (hzy hz')).1) (by simp)
      have hh := vanish_gradient hp hu (fun a h => hz a (fun j => hy (h j)))
        (fun j => hzy (ha j)) hd
      exact hnz (congrFun hh i)
    have he := DegreeCalculus.constant hd
    rw [he,eval_C] at hv
    rw [he,hv,map_zero]
end
end TransformedGrid
