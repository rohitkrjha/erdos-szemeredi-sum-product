import CrossingProof.ExactTiles

/- Chapter 8. §8.7. Keep disjoint families of inequalities separate. The combined test is exactly conjunction, including the external inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1770000
noncomputable section
open Classical
namespace SumProductProof.Second

open Soup Codec
variable {s : Scale}

structure Columns (s : Scale) (R C : Type) where
  row : R → C → ℤ
  ext : s.pid × Bool → C → ℤ
  threshold : C → Bool

namespace Columns
open Multiset
variable {R C E : Type} (F : Columns s R C) (G : Columns s R E)

def holds (m : Multiset R) (x : s.Input) :=
  ∀ c, (m.map F.row).sum c + ∑ i, F.ext (i,x i) c ≤ (F.threshold c).toNat

def plus : Columns s R (C ⊕ E) where
  row r := Sum.elim (F.row r) (G.row r)
  ext i := Sum.elim (F.ext i) (G.ext i)
  threshold := Sum.elim F.threshold G.threshold

lemma both (m : Multiset R) (x : s.Input) :
    (F.plus G).holds m x ↔ F.holds m x ∧ G.holds m x := by
  have left (c : C) : (m.map (F.plus G).row).sum (.inl c) = (m.map F.row).sum c := by
    rw [Pi.multiset_sum_apply,Pi.multiset_sum_apply,map_map,map_map]
    rfl
  have right (c : E) : (m.map (F.plus G).row).sum (.inr c) = (m.map G.row).sum c := by
    rw [Pi.multiset_sum_apply,Pi.multiset_sum_apply,map_map,map_map]
    rfl
  exact ⟨fun a => ⟨fun c => by rw [← left]; exact a (.inl c),
                     fun c => by rw [← right]; exact a (.inr c)⟩,
    by rintro ⟨a,b⟩ (c | c); exact (by rw [left]; exact a c); exact (by rw [right]; exact b c)⟩

def plain (s : Scale) (f : R → C → ℤ) : Columns s R C := ⟨f,fun _ => 0,fun _ => false⟩

lemma plain_iff (f : R → C → ℤ) (m : Multiset R) (x : s.Input) :
    (plain s f).holds m x ↔ ∀ c, (m.map f).sum c ≤ 0 := by
  simp [holds,plain]
end Columns

end SumProductProof.Second

end

