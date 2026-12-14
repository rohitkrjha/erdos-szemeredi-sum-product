import CrossingProof.Neighbors
import CrossingProof.Subgraph

/- Chapter 8. §8.3. Count all crossing ports with multiplicity and distinguish them from the ordered adjacencies of the simple minor. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map

variable {V I : Type} (G : Map V) (p : V → I)

def arcs (s : Finset I) : Finset (I × I) :=
  (s ×ˢ s).filter fun z => z.1 ≠ z.2 ∧ ∃ d, p d.1 = z.1 ∧ p (G.flip d).1 = z.2

@[simp] lemma mem_arcs (s : Finset I) (z : I × I) : z ∈ G.arcs p s ↔
    z.1 ∈ s ∧ z.2 ∈ s ∧ z.1 ≠ z.2 ∧ ∃ d, p d.1 = z.1 ∧ p (G.flip d).1 = z.2 := by
  simp [arcs,and_assoc]

lemma arc_swap {s : Finset I} {i j} (h : (i,j) ∈ G.arcs p s) : (j,i) ∈ G.arcs p s := by
  obtain ⟨a,b,n,d,e,f⟩ := (G.mem_arcs p ..).mp h
  exact (G.mem_arcs p ..).mpr ⟨b,a,n.symm,G.flip d,f,by rw [flip_flip,e]⟩

def Sparse (k : ℕ) := ∀ {J : Type} [Finite J] (r : V → J), G.Part r →
    ∀ s, (G.arcs r s).card ≤ 6*s.card + 12*k

def cross : ℕ := Nat.card {d : Dart V // p d.1 ≠ p (G.flip d).1}

lemma cross_le [Finite V] : G.cross p ≤ 4*Nat.card V := by
  have a : G.cross p ≤ Nat.card (Dart V) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rwa [Nat.card_prod,Nat.card_fin,mul_comm] at a

lemma card_range_le_cross_add_one [Finite V] (h : G.Preconn) (key : V → I) :
    Nat.card (Set.range key) ≤ G.cross key + 1 := by
  cases isEmpty_or_nonempty V with
  | inl e =>
    apply (Nat.card_le_card_of_surjective (Set.rangeFactorization key)
      Set.rangeFactorization_surjective).trans
    simp
  | inr ne =>
    let v : V := Classical.choice ne
    let D := {d : Dart V // key d.1 ≠ key (G.flip d).1}
    let f (u : Option D) := Set.rangeFactorization key (u.elim v fun d => d.val.1)
    have onto : Function.Surjective f := by
      rintro ⟨_,y,rfl⟩
      refine (h v y).induct (P:=fun z => ∃ i, f i = Set.rangeFactorization key z) ⟨none,rfl⟩ ?_
      rintro z i ⟨a,ha⟩
      by_cases e : key z = key (G.flip (z,i)).1
      · exact ⟨a,ha.trans (Subtype.ext e)⟩
      exact ⟨some ⟨G.flip (z,i),by simpa using Ne.symm e⟩,rfl⟩
    simpa [D,cross] using Nat.card_le_card_of_surjective f onto

end SumProductProof.Map

end

