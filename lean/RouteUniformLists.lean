import SectionRoutes

/- Uniform lists can be reindexed by a genuine permutation.
Keeping the length as an explicit multiple permits all the
lists needed by a finite family of expansions to coexist. -/
set_option autoImplicit false
set_option maxHeartbeats 810000
namespace UniformLists
noncomputable section
open Classical Finset SubsetShift SectionRoutes

variable {ι I J R D E : Type} [DecidableEq ι]
   [Fintype I] [Fintype J] [Fintype R] [Fintype D] [Fintype E]
   {P : Budget} {x : I → G ι ℤ} {y : J → G ι ℤ} {u : R → G ι ℤ}
   {f : D → I} {g : E → I} {m n a l a' l' : ℕ}

def Uniform (f : D → I) : Prop :=
  ∃ (T : Type) (_ : Finite T) (_ : Nonempty T) (e : D ≃ I × T), ∀ i, (e i).1 = f i

omit [Fintype D] [Fintype I] in
lemma same (I : Type) : Uniform (id : I → I) :=
  ⟨Unit,inferInstance,inferInstance,(Equiv.prodPUnit I).symm,fun _ => rfl⟩

omit [Fintype D] [Fintype I] in
lemma fst_copy (hf : Uniform f) (E : Type) [Finite E] [Nonempty E] :
    Uniform (fun w : D × E => f w.1) := by
  obtain ⟨T,iT,nT,e,he⟩ := hf
  exact ⟨T × E,inferInstance,inferInstance,
    (Equiv.prodCongr e (Equiv.refl E)).trans (Equiv.prodAssoc _ _ _),fun w => he w.1⟩

omit [Fintype D] [Fintype E] [Fintype I] in
lemma change (hf : Uniform f) (e : E ≃ D) : Uniform (f ∘ e) := by
  obtain ⟨T,iT,nT,d,hd⟩ := hf
  exact ⟨T,iT,nT,e.trans d,fun w => hd (e w)⟩

lemma divides (hf : Uniform f) : Fintype.card I ∣ Fintype.card D := by
  obtain ⟨T,iT,_,e,_⟩ := hf
  let := Fintype.ofFinite T
  exact ⟨Fintype.card T,(Fintype.card_congr e).trans (Fintype.card_prod _ _)⟩

lemma align [Nonempty D] (hf : Uniform f) (hg : Uniform g)
    (hc : Fintype.card D = Fintype.card E) : ∃ e : D ≃ E, g ∘ e = f := by
  obtain ⟨T,iT,_,d,hd⟩ := hf
  obtain ⟨U,iU,_,e,he⟩ := hg
  let := Fintype.ofFinite T
  let := Fintype.ofFinite U
  have hi : 0 < Fintype.card I := Fintype.card_pos_iff.mpr (Nonempty.map f inferInstance)
  have h : Fintype.card T = Fintype.card U := by
    apply Nat.eq_of_mul_eq_mul_left hi
    rw [← Fintype.card_prod,← Fintype.card_prod,← Fintype.card_congr d,← Fintype.card_congr e,hc]
  let w := Fintype.equivOfCardEq h
  refine ⟨(d.trans (Equiv.prodCongr (Equiv.refl I) w)).trans e.symm,?_⟩
  funext j
  simp only [Function.comp_apply,Equiv.trans_apply,← he,Equiv.apply_symm_apply]
  exact hd j

lemma form [Nonempty D] (h : Fintype.card I ∣ Fintype.card D) :
    ∃ f : D → I, Uniform f := by
  obtain ⟨m,hm⟩ := h
  have hp : 0 < m := Nat.pos_of_ne_zero fun h0 =>
    Fintype.card_ne_zero (α:=D) (by rw [hm,h0,mul_zero])
  have hn : Nonempty (Fin m) := ⟨⟨0,hp⟩⟩
  let d : D ≃ I × Fin m := Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,hm])
  exact ⟨fun j => (d j).1,Fin m,inferInstance,hn,d,fun _ => rfl⟩

structure Road (P : Budget) (x : I → G ι ℤ) (y : J → G ι ℤ) (m a l : ℕ) : Prop where
  pos : 0 < m
  src : Fintype.card I ∣ m
  dst : Fintype.card J ∣ m
  use : ∀ {D : Type} [Fintype D] [DecidableEq D] [Nonempty D],
    m ∣ Fintype.card D → ∀ (f : D → I) (g : D → J),
      Uniform f → Uniform g → Both P (x ∘ f) (y ∘ g) a l

lemma permutation [DecidableEq D] [Nonempty D] {s t : D → I}
    (hs : Uniform s) (ht : Uniform t) (x : I → G ι ℤ) (P : Budget) :
    Both P (x ∘ s) (x ∘ t) 0 0 := by
  obtain ⟨e,he⟩ := align ht hs rfl
  exact pairing e ∅ (by simp) (fun i _ => congrArg x (congrFun he i))

lemma extend [DecidableEq E] [Nonempty E] {s : E → I} {t : E → J}
    (hs : Uniform s) (ht : Uniform t) (h : Both P (x ∘ s) (y ∘ t) a l) :
    Road P x y (Fintype.card E) a l := by
  refine ⟨Fintype.card_pos,divides hs,divides ht,?_⟩
  intro D _ _ _ hd f g hf hg
  obtain ⟨w,hw⟩ := form hd
  obtain ⟨T,iT,nT,e,_⟩ := hw
  let := Fintype.ofFinite T
  have h₁ : Uniform (fun i : D => s (e i).1) := change (fst_copy hs T) e
  have h₂ : Uniform (fun i : D => t (e i).1) := change (fst_copy ht T) e
  have h₃ := glue (permutation hf h₁ x P) (relabel (repeat_left h T) e)
  simpa only [zero_add,add_zero] using glue h₃ (permutation h₂ hg y P)

lemma trivial_road [Nonempty I] (x : I → G ι ℤ) (P : Budget) :
    Road P x x (Fintype.card I) 0 0 :=
  ⟨Fintype.card_pos,dvd_refl _,dvd_refl _,fun _ _ _ hf hg => permutation hf hg x P⟩

lemma compose (h : Road P x y m a l) (h' : Road P y u n a' l') :
    Road P x u (m*n) (a+a') (l+l') := by
  refine ⟨Nat.mul_pos h.pos h'.pos,h.src.trans (Nat.dvd_mul_right ..),
    h'.dst.trans (Nat.dvd_mul_left ..),?_⟩
  intro D _ _ _ hd f g hf hg
  have hm := (Nat.dvd_mul_right m n).trans hd
  have hn := (Nat.dvd_mul_left n m).trans hd
  obtain ⟨w,hw⟩ := form (h.dst.trans hm)
  exact glue (h.use hm f w hf hw) (h'.use hn w g hw hg)

lemma increase (h : Road P x y m a l) (ha : a ≤ a') (hl : l ≤ l') :
    Road P x y m a' l' := by
  refine ⟨h.pos,h.src,h.dst,?_⟩
  intro D _ _ _ hd f g hf hg
  obtain ⟨p,q⟩ := h.use hd f g hf hg
  exact ⟨widen p ha hl,widen q ha hl⟩

end
end UniformLists
