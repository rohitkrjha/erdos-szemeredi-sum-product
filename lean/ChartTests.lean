import ChartChannels

/- The good columns test a small range of coefficients.
An exceptional channel may test any column. The total required
order depends only on the number of these exceptions. -/
set_option autoImplicit false
set_option maxHeartbeats 1260000
namespace ChartTests
noncomputable section
open Classical Finset SubsetShift WittChart ChartMaps MvPolynomial
  SignedWeights GroupGrading ChartExpansion ChartIndex ChartSections
  BlockPolynomials BlockMaps BlockTests ChartChannels IntegralExpressions

variable {ι J K : Type} [DecidableEq ι] [Fintype ι] [Fintype J] [Field K]
  {p : ℕ} [Fact p.Prime] [CharP K p] {r d l N : ℕ}

abbrev Big (ι : Type) [Fintype ι] [DecidableEq ι] (p d : ℕ) :=
  ↥(large ι p d)
abbrev Tiny (ι : Type) [Fintype ι] [DecidableEq ι] (p r : ℕ) :=
  ↥(small ι p r)
def risk (ι : Type) [Fintype ι] (p r d : ℕ) (bad : Finset J) (j : J) : ℤ :=
  ↑(r*p^Dim ι) + if j ∈ bad then ↑(d*p^Dim ι) else 0

omit [DecidableEq ι] in
lemma risk_total (ι : Type) [Fintype ι] (p r d : ℕ) (bad : Finset J) :
    ∑ j, risk ι p r d bad j =
      (((Fintype.card J*r + bad.card*d)*p^Dim ι:ℕ):ℤ) := by
  unfold risk
  rw [sum_add_distrib,← sum_filter]
  simp [mul_assoc,add_mul]

omit [Fintype J] in
lemma on_column (h : small ι p r ⊆ large ι p d) (g : G ι ℤ)
    (bad : Finset J) (j : J) (v : Big ι p d → K)
    (hv : j ∉ bad → v ∈ LinearMap.range (family p K h g)) :
    Localized (ord p) (risk ι p r d bad j) (ChartExpansion.expand p K g) v := by
  by_cases hj : j ∈ bad
  · let hh : large ι p d ⊆ large ι p d := Subset.refl _
    refine ⟨large ι p d,(coordinatesEquiv (integral p K g) hh).symm v,?_,?_⟩
    · intro y
      rw [risk,ite_eq_left hj]
      exact ((measured p y.val).1.trans (mem_large.mp y.property)).trans
        (le_add_of_nonneg_left (by positivity))
    intro x
    exact (congrFun (sections (integral p K g) hh v) x).symm.trans
      (eval_formula g hh v x)
  obtain ⟨b,rfl⟩ := hv hj
  refine ⟨small ι p r,(coordinatesEquiv (integral p K g) h).symm b,?_,eval_formula g h b⟩
  intro y
  rw [risk,ite_eq_right hj,add_zero]
  exact mem_small.mp y.property

def liftIndex (h : small ι p r ⊆ large ι p d) (b : J → Tiny ι p r) :=
  fun j => (⟨b j,h (b j).property⟩ : Big ι p d)

omit [CharP K p] in
lemma degree_atom (h : small ι p r ⊆ large ι p d) (b : J → Tiny ι p r) (j : J) :
    Bound (localWeight j (deg p)) ((stepCount ι:ℤ) * ↑(r*p^Dim ι))
      (atomAt K (liftIndex h b)) := by
  intro x hx
  rw [atomAt,mem_support_iff,coeff_monomial] at hx
  have he : index (liftIndex h b) = x := of_not_not fun hh => hx (ite_eq_right hh)
  rw [← he,index,one_weight,part_merge]
  exact (measured p (b j).val).2.trans (mul_le_mul_of_nonneg_left
    (mem_small.mp (b j).property) (Nat.cast_nonneg _))

def Per (p l : ℕ) (f : Scalars J ι K) :=
  ∀ j, Bound (localWeight j (cost ι p)) (↑(l*p^Dim ι)) f

lemma shape (h : small ι p r ⊆ large ι p d) (b : J → Tiny ι p r)
    (g : J → G ι ℤ) (hd : stepCount ι*(r+l) ≤ d)
    {f : Scalars J ι K} (hf : Per p l f) :
    Shaped (large ι p d) (atomAt K (liftIndex h b) * ChartChannels.transfer p K g f) := by
  intro x hx j
  apply mem_large.mpr
  rw [← one_weight]
  refine (((degree_atom h b j).mul (per_block g j (hf j))) x hx).trans ?_
  rw [← mul_add,← Nat.cast_add,← add_mul,← Nat.cast_mul,← mul_assoc]
  exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ hd)

def reading (h : small ι p r ⊆ large ι p d) (b : J → Tiny ι p r)
    (g : J → G ι ℤ) (v : J → Big ι p d → K) : Scalars J ι K →ₗ[K] K :=
  (test v).comp ((LinearMap.mulLeft K (atomAt K (liftIndex h b))).comp
    (ChartChannels.transfer p K g).toLinearMap)

omit [CharP K p] [Fact p.Prime] [DecidableEq ι] [Fintype J] in
lemma per_one : Per p l (1 : Scalars J ι K) :=
  fun _ => (Bound.one _).mono (by positivity)

omit [CharP K p] [Fact p.Prime] [DecidableEq ι] [Fintype J] in
lemma Per.sub {f f' : Scalars J ι K} (hf : Per p l f) (hf' : Per p l f') :
    Per p l (f-f') := fun j => (hf j).sub (hf' j)

omit [CharP K p] in
lemma reading_one (h : small ι p r ⊆ large ι p d) (b : J → Tiny ι p r)
    (g : J → G ι ℤ) (v : J → Big ι p d → K) :
    reading h b g v 1 = ∏ j, projectTo K h (v j) (b j) := by
  change test v (atomAt K (liftIndex h b) * ChartChannels.transfer p K g 1) = _
  rw [map_one,mul_one,on_atom]
  rfl

theorem reading_zero (h : small ι p r ⊆ large ι p d) (b : J → Tiny ι p r)
    (g : J → G ι ℤ) (t : J → ℤ) (v : J → Big ι p d → K) (bad : Finset J)
    (hv : ∀ j ∉ bad, v j ∈ LinearMap.range (family p K h (target g t j)))
    (hd : stepCount ι*(r+l) ≤ d)
    (hn : (Fintype.card J*r + bad.card*d)*p^Dim ι ≤ N)
    {f : Scalars J ι K} (hf : Per p l f)
    (hz : JetBounds.High (pointZ p (Dim ι) K t) ((N:ℤ)+1) f) :
    reading h b g v f = 0 := by
  apply BlockTests.kill (r:=risk ι p r d bad) (N:=(N:ℤ)) (w:=ord p)
    (u:=ChartExpansion.expand p K ∘ target g t)
  · exact fun j => on_column h _ bad j (v j) (hv j)
  · rw [risk_total,Nat.cast_le]
    exact hn
  · exact shape h b g hd hf
  exact all_orders g t hz _

end
end ChartTests
