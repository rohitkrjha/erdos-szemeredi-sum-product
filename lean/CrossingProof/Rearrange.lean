import CrossingProof.OccurrenceTable

/- Chapter 8. §8.4. Two tabulations coincide exactly when a reindexing identifies every entry. A projection to distinct records then fixes each lifted entry. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace Multiset

open Function
variable {I J X Y : Type*}

variable [Finite I] [Finite J]
lemma tab_reindex (e : I ≃ J) (g : J → X) : tab (fun i => g (e i)) = tab g := by
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  rw [tab_eq_sum,tab_eq_sum]
  exact e.sum_comp (fun j => {g j})

lemma tab_eq_iff {f : I → X} {g : J → X} :
    tab f = tab g ↔ ∃ e : I ≃ J, ∀ i, f i = g (e i) := by
  constructor
  · intro h
    have card (x : X) : Nat.card {i // f i = x} = Nat.card {j // g j = x} :=
      (count_tab f x).symm.trans ((congrArg (count x) h).trans (count_tab g x))
    let e x := Classical.choice (Finite.card_eq.mp (card x))
    exact ⟨Equiv.ofFiberEquiv e,fun i => (Equiv.ofFiberEquiv_map e i).symm⟩
  rintro ⟨e,he⟩
  rw [funext he]
  exact tab_reindex e g

universe u
lemma exists_tab {A : Type u} (m : Multiset A) :
    ∃ (J : Type u) (_ : Fintype J) (f : J → A), tab f = m :=
  ⟨m,inferInstance,(fun a => ↑a),by rw [tab_def]; exact m.map_univ_coe⟩

lemma exists_tab_of_map_eq {p : Y → X} {m : Multiset Y} {f : I → X}
    (h : m.map p = tab f) :
    ∃ g : I → Y, tab g = m ∧ ∀ i, p (g i) = f i := by
  obtain ⟨J,_,g,rfl⟩ := exists_tab m
  rw [map_tab] at h
  obtain ⟨e,he⟩ := tab_eq_iff.mp h.symm
  exact ⟨g ∘ e,tab_reindex e g,fun i => (he i).symm⟩

lemma tab_ext {f : I → X} (inj : Injective f) {p : Y → X} {g h : I → Y}
    (a : ∀ i, p (g i) = f i) (b : ∀ i, p (h i) = f i) (e : tab g = tab h) : g = h := by
  obtain ⟨q,hq⟩ := tab_eq_iff.mp e
  funext i
  have fixed : q i = i := inj (by rw [← b,← hq,a])
  rw [hq,fixed]

lemma tab_sigma {K : I → Type*} [∀ i, Finite (K i)] (f : Sigma K → X) :
    tab f = (tab fun i => tab fun j => f ⟨i,j⟩).sum := by
  let _ := Fintype.ofFinite I
  let _ : ∀ i, Fintype (K i) := fun _ => Fintype.ofFinite _
  rw [tab_eq_sum,sum_tab,Fintype.sum_sigma]
  simp_rw [tab_eq_sum]

lemma tab_prod (f : I × J → X) : tab f = (tab fun i => tab fun j => f (i,j)).sum := by
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  rw [tab_eq_sum,sum_tab,Fintype.sum_prod_type]
  simp_rw [tab_eq_sum]

end Multiset

end

