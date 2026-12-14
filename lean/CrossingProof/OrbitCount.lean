import CrossingProof.ClosedWords

/- Chapter 8. §8.3. A cycle is represented by all scalar functions constant along its successor. Selecting two or three successive darts gives the counting inequalities. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Euler

open Function
variable {D : Type}

def markCycle (f : D → D) (d : D) : {z : D → ℚ // ∀ a, z (f a) = z a} → ℚ :=
  fun z => z.val d
abbrev Cycles (f : D → D) := Set.range (markCycle f)
abbrev tag (f : D → D) (d : D) : Cycles f := Set.rangeFactorization (markCycle f) d

lemma tag_step (f : D → D) (d) : tag f (f d) = tag f d :=
  Subtype.ext (funext fun z => z.property d)

lemma realize {f : D → D} (z : D → ℚ) (h : ∀ d, z (f d) = z d) :
    ∃ a : Cycles f → ℚ, ∀ d, a (tag f d) = z d :=
  ⟨fun t => t.val ⟨z,h⟩,fun _ => rfl⟩

lemma cycle_count [Finite D] (f : D → D) {n : ℕ} (seq : D → Fin n → D)
    (stay : ∀ d i, tag f (seq d i) = tag f d) (distinct : ∀ d, Injective (seq d)) :
    n*Nat.card (Cycles f) ≤ Nat.card D := by
  choose rep hr using (Set.rangeFactorization_surjective (f := markCycle f))
  let g (p : Fin n × Cycles f) := seq (rep p.2) p.1
  have label (i t) : tag f (g (i,t)) = t := (stay _ _).trans (hr t)
  have inj : Injective g := by
    rintro ⟨i,t⟩ ⟨j,s⟩ h
    have eq : t = s := (label i t).symm.trans ((congrArg (tag f) h).trans (label j s))
    subst s
    exact Prod.ext (distinct _ h) rfl
  simpa only [Nat.card_prod,Nat.card_fin] using Nat.card_le_card_of_injective g inj

lemma at_least_two [Finite D] (f : D → D) (n : ∀ d, f d ≠ d) :
    2*Nat.card (Cycles f) ≤ Nat.card D := by
  apply cycle_count f (fun d => ![d,f d])
  · intro d i
    fin_cases i
    · rfl
    exact tag_step f d
  intro d i j e
  fin_cases i <;> fin_cases j <;> simp_all [Ne.symm (n d)]

lemma at_least_three [Finite D] (f : D → D) (n : ∀ d, f d ≠ d)
    (m : ∀ d, f (f d) ≠ d) : 3*Nat.card (Cycles f) ≤ Nat.card D := by
  apply cycle_count f (fun d => ![d,f d,f (f d)])
  · intro d i
    fin_cases i
    · rfl
    · exact tag_step f d
    exact (tag_step f _).trans (tag_step f d)
  intro d i j e
  fin_cases i <;> fin_cases j <;>
    simp_all [Ne.symm (n d),Ne.symm (m d),Ne.symm (n (f d))]

end SumProductProof.Map.Euler

end

