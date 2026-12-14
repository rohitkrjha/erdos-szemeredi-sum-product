import BooleanPotential
import ExponentDigits

/- Solve the polynomial equations for a square-zero truncation
by induction on the cardinality of the indexing set. -/
set_option autoImplicit false
set_option maxHeartbeats 1080000
namespace BooleanRecurrence
noncomputable section
open Classical Finset SignSwitch BooleanOperators BooleanLaplacian BooleanPotential
  MvPolynomial GradedRetraction EncodedTests ExponentDigits
open Finsupp (weight)

variable {I J K M : Type} [DecidableEq I] [Fintype I] [Fintype J] [Field K]
  [AddCommGroup M] {p d D : ℕ} {A : I → J → ℤ}

structure Table (A : I → J → ℤ) (K : Type) [Field K] (d : ℕ) where
  w : Finset I → MvPolynomial J K
  start : w ∅ = 1
  degree : ∀ s : Finset I, Layer (ones J) s.card (w s)
  rule : ∀ j (s : Finset I), s.card < d → down A j w s = X j * w s

omit [Fintype J] in
lemma neighbors (j : J) (s : Finset I) {v w : Finset I → M}
    (h : ∀ t : Finset I, t.card = s.card+1 → v t = w t) :
    down A j v s = down A j w s := by
  rw [down_at,down_at]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · simp only [take_apply,ite_eq_left hi]
  rw [take_apply,take_apply,ite_eq_right hi,ite_eq_right hi,h _ (card_insert_of_notMem hi)]

omit [Fintype J] in
lemma disjoint (j : J) (s : Finset I) {v : Finset I → M}
    (h : ∀ t : Finset I, t.card = s.card+1 → v t = 0) :
    down A j v s = 0 :=
  (neighbors (A:=A) j s (w:=0) h).trans (congrFun (map_zero _) s)

omit [Fintype J] in
lemma degree_one (x : J →₀ ℕ) : weight (ones J) x = x.degree := by
  simp [Finsupp.weight_apply,Finsupp.sum,ones,Finsupp.degree_apply]

omit [Fintype J] in
lemma graded {f : MvPolynomial J K} {n : ℕ} :
    f ∈ homogeneousSubmodule J K n ↔ Layer (ones J) n f := by
  rw [mem_homogeneousSubmodule]
  exact ⟨fun h x hx => h (mem_support_iff.mp hx),
    fun h _ hx => h _ (mem_support_iff.mpr hx)⟩

variable [CharP K p] [Nonempty I]

theorem next (h : Design A) (hd : 100*D ≤ Fintype.card I)
    (hp : threshold A D < p) (hl : d ≤ D) (T : Table A K d) :
    ∃ v : Finset I → MvPolynomial J K, (∀ s, Layer (ones J) (d+1) (v s)) ∧
      ∀ j (s : Finset I), s.card = d → down A j v s = X j * T.w s := by
  let H := homogeneousSubmodule J K (d+1)
  let _ : Module.Finite K H := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  let a (j : J) (s : Finset I) := if s.card = d then X j * T.w s else 0
  have ha (j : J) (s : Finset I) : a j s ∈ H := by
    apply graded.mpr
    by_cases hs : s.card = d
    · change Layer (ones J) (d+1) (if s.card = d then X j * T.w s else 0)
      rw [ite_eq_left hs,add_comm]
      have h₁ := T.degree s
      rw [hs] at h₁
      exact mul_at (variable_at K (ones J) j) h₁
    rw [show a j s = 0 from ite_eq_right hs]
    exact GradedRetraction.empty _ _ _
  let b : Forms I J H := fun j s => ⟨a j s,ha j s⟩
  have hb (j : J) : Only d (b j) := fun s hs => Subtype.ext (ite_eq_right hs)
  have he (j k : J) (s : Finset I) (hs : s.card+1 = d) :
      H.subtype (down A j (b k) s) = X k * (X j * T.w s) := by
    rw [← T.rule j s (by omega)]
    refine (down_map A j (b k) s H.subtype.toAddMonoidHom).trans ?_
    refine Eq.trans ?_ (down_map A j T.w s (AddMonoidHom.mulLeft (X k))).symm
    exact neighbors j s fun t ht => ite_eq_left (ht.trans hs)
  have hc : Cycles A d b := by
    refine ⟨hb,?_⟩
    intro j k
    funext s
    by_cases hs : s.card+1 = d
    · apply H.subtype_injective
      rw [he j k s hs,he k j s hs,mul_left_comm]
    rw [disjoint j s (fun t ht => hb k t (ht ▸ hs)),
      disjoint k s (fun t ht => hb j t (ht ▸ hs))]
  obtain ⟨v,_,hv⟩ := potential K h hd hp hl hc
  refine ⟨fun s => H.subtype (v s),fun s => graded.mp (v s).property,?_⟩
  intro j s hs
  refine (down_map A j v s H.subtype.toAddMonoidHom).symm.trans ?_
  rw [hv]
  exact ite_eq_left hs

theorem build (h : Design A) (hd : 100*D ≤ Fintype.card I)
    (hp : threshold A D < p) (hl : d ≤ D) : Nonempty (Table A K d) := by
  induction d with
  | zero =>
    refine ⟨⟨fun s => if s = ∅ then 1 else 0,by simp,?_,?_⟩⟩
    · intro s
      split
      · rename_i he
        rw [he,card_empty,← map_one (C : K →+* MvPolynomial J K)]
        exact scalars _ _
      exact GradedRetraction.empty _ _ _
    intro j s hs
    omega
  | succ d ih =>
    obtain ⟨T⟩ := ih (by omega)
    obtain ⟨v,hv,he⟩ := next h hd hp (by omega) T
    let u (s : Finset I) := if s.card = d+1 then v s else T.w s
    refine ⟨⟨u,by simp [u,T.start],?_,?_⟩⟩
    · intro s
      unfold u
      split
      · rename_i hs; rw [hs]; exact hv _
      exact T.degree _
    intro j s hs
    have hu : u s = T.w s := ite_eq_right hs.ne
    rw [hu]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hs) with hs|hs
    · exact (neighbors (A:=A) j s (v:=u) (w:=T.w)
        (fun t ht => ite_eq_right (by omega))).trans (T.rule j s hs)
    exact (neighbors (A:=A) j s (v:=u) (w:=v)
      (fun t ht => ite_eq_left (by omega))).trans (he j s hs)

end
end BooleanRecurrence
