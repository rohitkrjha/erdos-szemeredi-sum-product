import CrossingProof.MinorLists

/- Chapter 8. §8.3. The routed skew currents on the minor assemble to a genuine flow. An unused strand between parts carries zero. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Minor

variable {V I : Type} {G : Map V} {p : V → I} {s : Finset I}

def Skew (x : I → I → ℚ) := ∀ i j, x j i = -x i j
def Balanced (l : I → List I) (x : I → I → ℚ) := ∀ i, ((l i).map (x i)).sum = 0

namespace Drawing

variable (D : Drawing G p s)

def word (i : I) := (D.b i).map (ends G p i)
abbrev row (G : Map V) (p : V → I) (i : I) (x : I → I → ℚ) :=
  x i ∘ ends G p i

def part (i : I) : (I → I → ℚ) →ₗ[ℚ] Dart (Block p i) → ℚ where
  toFun x := (D.routes i).route (row G p i x)
  map_add' x y := (D.routes i).route.map_add (row G p i x) (row G p i y)
  map_smul' c x := (D.routes i).route.map_smul c (row G p i x)

abbrev atDart (p : V → I) (d : Dart V) : Dart (Block p (p d.1)) := (⟨_,rfl⟩,d.2)

def lift : (I → I → ℚ) →ₗ[ℚ] Dart V → ℚ where
  toFun x d := D.part _ x (atDart p d)
  map_add' x y := funext fun d => congrFun ((D.part _).map_add x y) (atDart p d)
  map_smul' c x := funext fun d => congrFun ((D.part _).map_smul c x) (atDart p d)

lemma restrict (x) i (d : Dart (Block p i)) : D.lift x (down d) = D.part i x d := by
  obtain ⟨⟨v,hv⟩,q⟩ := d
  subst i
  rfl

lemma bal {x} (h : Balanced D.word x) (i) : ((D.b i).map (row G p i x)).sum = 0 := by
  simpa only [word,List.map_map,row] using h i

lemma flow {x} (a : Skew x) (h : Balanced D.word x) : G.Flow [] (D.lift x) := by
  have localF i : (sub G p i).Flow (D.b i) (D.part i x) := (D.routes i).flow _ (D.bal h i)
  have val d (g : D.use d) : D.lift x d = x (p d.1) (p (G.flip d).1) :=
    (D.routes _).agree (row G p _ x) (atDart p d) ((D.mem _ _).mpr g)
  have off d (g : ¬D.use d) (z : p (G.flip d).1 ≠ p d.1) : D.lift x d = 0 := by
    have n := (localF _).neg (atDart p d) (mt (D.mem _ _).mp g)
    rw [G.induce_flip_of_neg _ _ z] at n
    exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp n)
  refine ⟨fun v => (localF _).sum ⟨v,rfl⟩,?_⟩
  intro d _
  by_cases g : D.use d
  · rw [val _ (D.opp _ g),val _ g,flip_flip]
    exact a _ _
  by_cases z : p (G.flip d).1 = p d.1
  · have e : down ((sub G p _).flip (atDart p d)) = G.flip d := by
      rw [G.induce_flip_of_pos _ _ z]
    rw [← e,D.restrict]
    exact (localF _).neg (atDart p d) (mt (D.mem _ _).mp g)
  have ng : ¬ D.use (G.flip d) := fun v => g (by simpa using D.opp _ v)
  rw [off _ ng (by simpa using Ne.symm z),off _ g z,neg_zero]

end Drawing

end SumProductProof.Map.Minor

end

