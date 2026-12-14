import CrossingProof.PointEdges

/- Chapter 8. §8.3. Read one oriented dart from every genuine edge and one from each mark. Unmarked free darts are forced to carry zero. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Euler.Net

open Function Module
variable {V : Type} {b : ℕ} (N : Net V b)

variable [Fintype V]

lemma rank_of_samples (E : Submodule ℚ (Dart V → ℚ)) (P : Dart V → Prop)
    (bij : Bijective fun u : E => fun d : Subtype P => u.val d.val) :
    finrank ℚ E = Nat.card (Subtype P) := by
  let read : E →ₗ[ℚ] (Subtype P → ℚ) := {
    toFun u d := u.val d.val
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }
  rw [(LinearEquiv.ofBijective read bij).finrank_eq,finrank_pi,Nat.card_eq_fintype_card]

lemma edge_rank {K : Type} [LinearOrder K] (key : Dart V → K) (inj : Injective key)
    (P : Dart V → Prop) (spec : ∀ d, P d ↔ d ∈ N.boundary ∨ key d < key (N.g.flip d)) :
    finrank ℚ N.edges = Nat.card (Subtype P) := by
  apply rank_of_samples
  constructor
  · intro x y h
    have eq (d) (hd : P d) : x.val d = y.val d := congrFun h ⟨d,hd⟩
    refine Subtype.ext (funext fun d => ?_)
    by_cases a : P d
    · exact eq d a
    have outside : d ∉ N.boundary := fun e => a ((spec d).mpr (.inl e))
    have low := not_lt.mp fun e => a ((spec d).mpr (.inr e))
    rcases low.eq_or_lt with h|h
    · have z (u : N.edges) : u.val d = 0 := by
        have r := u.property d outside
        rw [inj h] at r
        exact neg_eq_self.mp r.symm
      rw [z,z]
    · rw [← neg_inj,← x.property d outside,← y.property d outside]
      exact eq _ ((spec _).mpr (.inr (by rw [flip_flip]; exact h)))
  intro f
  let read (d) := if e : P d then f ⟨d,e⟩ else 0
  let u (d) := if d ∈ N.boundary then read d else read d - read (N.g.flip d)
  have ok : u ∈ N.edges := by
    intro d hd
    simp [u,hd,N.other hd]
  refine ⟨⟨u,ok⟩,funext fun d => ?_⟩
  have atd : read d.val = f d := by simp [read,d.property]
  change u d.val = _
  unfold u
  split
  · exact atd
  rename_i h
  have k := ((spec _).mp d.property).resolve_left h
  have off : ¬P (N.g.flip d.val) := by
    rw [spec,flip_flip]
    exact not_or.mpr ⟨N.other h,not_lt.mpr k.le⟩
  rw [atd,show read (N.g.flip d.val) = 0 by simp [read,off],sub_zero]

end SumProductProof.Map.Euler.Net

end

