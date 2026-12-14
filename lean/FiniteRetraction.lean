import PriceContinuity
import DescentOfSimulation

/- Any fixed input dictionary and any fixed output menu fit in a finite retraction. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
open Menu
variable {S R T : Type} {f : S → R} {g : R → S} {n m : ℕ} {x y : Tile S}
    {u v : Tile R} {A B : Menu S} {C L : Menu R}
    {D : Finset (ℕ × Tile S)} {E : Finset (ℕ × Tile R)}

open Filter

lemma enclose [Nonempty S] (D : Finset (ℕ × Tile S)) (B : Menu S) :
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R) (f : S → R) (g : R → S),
      Function.LeftInverse f g ∧ (∀ d ∈ D, Tile.Inside g d.2) ∧
      Menu.send g (Menu.send f B) = B := by
  let U := D.image Prod.snd ∪ B.val
  let s := Classical.arbitrary S
  let K : Finset S := insert s (U.biUnion fun x => x.read.rangeSet)
  let a : ↥K := ⟨s,Finset.mem_insert_self ..⟩
  let f : S → ↥K := fun x => if h : x ∈ K then ⟨x,h⟩ else a
  let g : ↥K → S := Subtype.val
  have h : Function.LeftInverse f g := by intro x; simp [g,f]
  have k (x : Tile S) (hx : x ∈ U) : Tile.Inside g x := by
    intro t ht
    have e : t ∈ K := Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨x,hx,(x.read.mem_rangeSet t).mpr ht⟩)
    exact ⟨⟨t,e⟩,rfl⟩
  refine ⟨↥K,inferInstance,⟨a⟩,f,g,h,fun d hd => k d.2 (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ hd)),?_⟩
  apply Subtype.ext
  rw [send_val,send_val,Finset.image_image]
  have e : ∀ t ∈ B.val, (Tile.send g ∘ Tile.send f) t = id t :=
    fun t ht => (k t (Finset.mem_union_right _ ht)).restore h
  exact (Finset.image_congr e).trans Finset.image_id

lemma Word.enclosed (k : ∀ d ∈ D, Tile.Inside g d.2)
    (a : Function.LeftInverse f g) (h : Word D n x) : Tile.Inside g x := by
  have u : Tile.send g (Tile.send f x) = x := by
    induction h with
    | nil => simp
    | step h e ih => rw [map_mul,map_mul,ih,(k _ e).restore a]
  exact Eq.mp (congrArg (Tile.Inside g) u) (Tile.inside g (Tile.send f x))


end
end Ledger
