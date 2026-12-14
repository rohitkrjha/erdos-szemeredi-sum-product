import BoardFourSites

/- A word with one distinguished letter. Its position is available
at one site, and the other sites retain all their data in order. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace MarkedWords
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Finset FourSites
variable {X K B : Type} {L : Board Plane X} {z : Plane} {m : ℕ}

abbrev Space (X : Type) (m : ℕ) := Fin m × (Fin m → X)

def marked (z : Plane) (L : Board Plane X) (m : ℕ) : Board Plane (Space X m) :=
  (Board.atom z (Fin m)).prod (L.pow m)

def word [CommMonoid K] (U Z : X → K) (m : ℕ) (x : Space X m) : K :=
  Z (x.2 x.1) * ∏ j ∈ univ.erase x.1, U (x.2 j)

lemma support {s : Finset Plane} (hz : z ∈ s) (hL : L.supp ⊆ s) :
    (marked z L m).supp ⊆ s :=
  (Board.supp_prod ..).trans (Set.union_subset
    ((Board.supp_atom ..).trans (Set.singleton_subset_iff.mpr hz)) ((L.supp_pow m).trans hL))

omit F in
lemma cast_word (U Z : X → ℤ) (m : ℕ) [CommRing K] :
    (Int.cast ∘ word U Z m : Space X m → K) =
    word (Int.cast ∘ U) (Int.cast ∘ Z) m := by
  funext x
  simp [word]

variable [CommSemiring K] [Fintype B] {P U Z : X → K}

/-- The only information needed from the distinguished site. -/
structure LocalChoice (L : Board Plane X) (z : Plane) (P U Z : X → K) (B : Type)
    [Fintype B] where
  old : X → K
  read : B → X → X
  weight : B → X → K
  atOld : L.At z old
  atWeight : ∀ b, L.At z (weight b)
  atRead : ∀ b x y, L.rel z x y → L.rel z (read b x) (read b y)
  fixed : ∀ b s, s ≠ z → ∀ x, L.rel s (read b x) x
  coefficient : ∀ x, P x * old x = U x
  new : ∀ x, ∑ b, P (read b x) * weight b x = Z x

lemma select [Finite X] (d : LocalChoice L z P U Z B) (m : ℕ) :
    (L.pow m).Res (tpow P m) (marked z L m) (word U Z m) := by
  let f (p : Space X m × B) (j : Fin m) :=
    if j = p.1.1 then d.read p.2 (p.1.2 j) else p.1.2 j
  let g (p : Space X m × B) := d.weight p.2 (p.1.2 p.1.1) *
    ∏ j ∈ univ.erase p.1.1, d.old (p.1.2 j)
  refine contract (N:=Board.atom z B) (f:=f) ?_ (g:=g) (Board.At.pure (s:=z) ?_) ?_
  · intro s p q h j
    by_cases he : s = z
    · subst s
      simp only [f,h.1.1 rfl,h.2 rfl]
      split
      · exact d.atRead _ _ _ (h.1.2 j)
      exact h.1.2 j
    have keep (u : Space X m × B) : L.rel s (f u j) (u.1.2 j) := by
      unfold f
      split
      · exact d.fixed _ _ he _
      exact L.refl _ _
    exact L.trans (keep p) (L.trans (h.1.2 j) (L.symm (keep q)))
  · intro p q h
    simp only [g,h.1.1 rfl,h.2 rfl]
    exact congrArg₂ (· * ·) (d.atWeight _ _ _ (h.1.2 _))
      (prod_congr rfl fun j _ => d.atOld _ _ (h.1.2 j))
  · intro x
    rw [word,← d.new,sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [tpow_apply,← mul_prod_erase _ _ (mem_univ x.1)]
    have he : ∏ j ∈ univ.erase x.1, P (f (x,b) j) =
        ∏ j ∈ univ.erase x.1, P (x.2 j) :=
      prod_congr rfl fun j hj => by simp only [f,ite_eq_right (mem_erase.mp hj).1]
    rw [he]
    simp only [g,f,ite_eq_left rfl,← d.coefficient,prod_mul_distrib]
    ring

end
end MarkedWords
