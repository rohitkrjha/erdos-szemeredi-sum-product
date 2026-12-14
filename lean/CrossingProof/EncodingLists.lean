import CrossingProof.RecordSystem

/- Chapter 8. §8.4. Bound multiset alphabets by choosing an ordered list and padding with an end marker. Separators and padding occupy distinct symbols in tuples. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Grammar

open Function
variable {I X Y : Type}

lemma finite_card_list [Finite X] {f : Y → List X} (hf : Injective f)
    {n : ℕ} (h : ∀ y, (f y).length ≤ n) : Finite Y ∧ Nat.card Y ≤ (Nat.card X + 1)^n := by
  let code (y : Y) (i : Fin n) := (f y)[i.val]?
  have inj : Injective code := by
    intro a b e
    apply hf
    apply List.ext_getElem?
    intro i
    by_cases g : i < n
    · exact congrFun e ⟨i,g⟩
    rw [List.getElem?_eq_none ((h _).trans (not_lt.mp g)),
      List.getElem?_eq_none ((h _).trans (not_lt.mp g))]
  refine ⟨Finite.of_injective code inj,?_⟩
  simpa [Nat.card_fun] using Nat.card_le_card_of_injective code inj

lemma finite_card_soup [Finite X] {f : Y → Multiset X} (hf : Injective f)
    {n : ℕ} (h : ∀ y, (f y).card ≤ n) : Finite Y ∧ Nat.card Y ≤ (Nat.card X+1)^n := by
  let g y := (f y).toList
  have inj : Injective g := fun u v e => hf (by
    simpa [g] using congrArg (fun a : List X => (a : Multiset X)) e)
  exact finite_card_list inj (n:=n) fun y => by simpa [g] using h y

def separate (a : List X) (c : List (Option X)) : List (Option X) := a.map some ++ none :: c

lemma decode_separator {a b : List X} {c d : List (Option X)} (h : separate a c = separate b d) :
    a = b ∧ c = d := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [separate]
  | cons x a ih =>
    cases b with
    | nil => simp [separate] at h
    | cons y b =>
      have e : x = y ∧ separate a c = separate b d := by simpa [separate] using h
      exact ⟨by rw [e.1,(ih e.2).1],(ih e.2).2⟩

lemma card_lists [Fintype I] [Finite X] {f : Y → I → List X} (hf : Injective f)
    {n : ℕ} (h : ∀ y, ∑ i, (f y i).length ≤ n) :
    Nat.card Y ≤ (Nat.card X+2)^(n + Fintype.card I) := by
  let g (l : List I) (y : Y) := l.flatMap fun i => (f y i).map some ++ [none]
  have read (l : List I) (a b : Y) (e : g l a = g l b) : ∀ i ∈ l, f a i = f b i := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have m := decode_separator (a:=f a i) (b:=f b i) (c:=g l a) (d:=g l b)
        (by simpa [g,separate] using e)
      simpa using And.intro m.1 (ih m.2)
  have inj : Injective (g Finset.univ.toList) := fun a b e =>
    hf (funext fun i => read _ a b e i (by simp))
  rw [show Nat.card X + 2 = Nat.card (Option X) + 1 by simp]
  refine (finite_card_list inj (n:=n + Fintype.card I) fun y => ?_).2
  simpa [g,List.length_flatMap,Finset.sum_add_distrib] using h y

lemma card_soups [Fintype I] {Z : I → Type} [∀ i, Finite (Z i)]
    {m : ℕ} (hm : ∀ i, Nat.card (Z i) ≤ m) {f : Y → ∀ i, Multiset (Z i)}
    (hf : Injective f) {n : ℕ} (h : ∀ y, ∑ i, (f y i).card ≤ n) :
    Nat.card Y ≤ (m+2)^(n + Fintype.card I) := by
  let lab (i : I) := (Finite.equivFin (Z i)).toEmbedding.trans (Fin.castLEEmb (hm i))
  let g y i := ((f y i).map (lab i)).toList
  have inj : Injective g := by
    intro y z e
    refine hf (funext fun i => Multiset.map_injective (lab i).injective ?_)
    simpa [g] using congrArg (fun l : List (Fin m) => (l : Multiset (Fin m))) (congrFun e i)
  simpa using card_lists inj (n:=n) (fun y => by simpa [g] using h y)

end SumProductProof.Grammar

end

