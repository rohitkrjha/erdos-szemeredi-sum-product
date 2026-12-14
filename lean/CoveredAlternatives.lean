import ShorterBundle

/- An alternative that costs at most the old supply once the new site disappears. -/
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

variable {a b : S} {X Y Z : Menu (Option S)}

def Covers (a b : S) (X : Menu (Option S)) (A : Menu S) :=
  ∀ u ∈ X.val, ∃ (x : Tile S) (j k r : ℕ), j+k = 2*r ∧
    u ≤ Tile.send some x * viaA a^j * viaB b^k ∧ Gives A (x * bit a b^r)

namespace Covers

lemma old (a b : S) (A : Menu S) : Covers a b (Menu.send some A) A := by
  intro u hu
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
  exact ⟨x,0,0,0,rfl,by simp,by simpa using Gives.of_mem hx⟩

lemma left (a b : S) : Covers a b (just (viaA a)^2) (just (bit a b)) := by
  rw [← map_pow]
  intro u hu
  rw [show u = _ from Finset.mem_singleton.mp hu]
  exact ⟨1,2,0,1,rfl,by simp,by simp⟩

lemma right (a b : S) : Covers a b (just (viaB b)^2) (just (bit a b)) := by
  rw [← map_pow]
  intro u hu
  rw [show u = _ from Finset.mem_singleton.mp hu]
  exact ⟨1,0,2,1,rfl,by simp,by simp⟩

lemma mul (h : Covers a b X A) (k : Covers a b Y B) : Covers a b (X*Y) (A*B) := by
  intro z hz
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hz
  obtain ⟨x,i,j,r,l,p,g⟩ := h _ hu
  obtain ⟨y,m,n,s,t,q,w⟩ := k _ hv
  refine ⟨x*y,i+m,j+n,r+s,by omega,?_,?_⟩
  · rw [map_mul,pow_add,pow_add]
    exact (Tile.pair_mono p q).trans_eq (by ac_rfl)
  rw [pow_add,← mul_mul_mul_comm]
  exact g.mul w

lemma alt (h : Covers a b X A) (k : Covers a b Y B) :
    Covers a b (Menu.alt X Y) (Menu.alt A B) := by
  intro z hz
  rcases Finset.mem_union.mp hz with p|p
  · obtain ⟨x,i,j,r,l,u,g⟩ := h _ p
    exact ⟨x,i,j,r,l,u,gives_alt.mpr (.inl g)⟩
  obtain ⟨x,i,j,r,l,u,g⟩ := k _ p
  exact ⟨x,i,j,r,l,u,gives_alt.mpr (.inr g)⟩

lemma power (h : Covers a b X A) (m : ℕ) : Covers a b (X^m) (A^m) := by
  induction m with
  | zero => simpa only [map_one,pow_zero] using old a b 1
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

lemma get (h : Covers a b X A) (k : Gives X (Tile.send some x)) : Gives A x := by
  obtain ⟨u,p,l⟩ := k
  obtain ⟨y,i,j,r,t,q,g⟩ := h _ p
  exact g.weaker (small_side t (l.trans q))

end Covers

end
end Ledger
