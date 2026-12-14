import JetCutoff

/- Integral reconstruction polynomials and their Witt evaluations. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
namespace IntegralExpressions
noncomputable section
open Classical Finset MvPolynomial WittTools WittGrading PivotEnergy WittEvaluation SignedWeights JetBounds
open SlotCounts (Slot Expn)
open Finsupp (weight)
open PivotChart UniversalResidues ResidueJets JetCutoff

variable {ι H Q K A α : Type} [Field K] [CommRing A]
variable {p s n a b : ℕ} [Fact p.Prime] {f : Scalar ι s K}
variable {c : Chart ι H Q} {x y : Expr α p s K} {z : Points α p s K}
variable {v : Tuple ι α p s K} {u : Tuple Q α p s K}

def atPoint (z : Points α p s K) :=
  change p (s+1) (run (RingHom.id K) z)

def around (z : Points α p s K) :=
  change p (s+1) (shift z)

def fixed (z : Points α p s K) :=
  (change p (s+1) (C : K →+* Scalar α s K)).comp (atPoint z)

structure Valid (a : ℕ) (x : Expr α p s K) : Prop where
  degB : Gr (deg p) a 0 x
  enB : Gr (en p) 0 1 x
  localB : ∀ z : Points α p s K, Gr (low p) (-1) 0 (around z x - fixed z x)

lemma Valid.mono (hx : Valid a x) (h : a ≤ b) : Valid b x :=
  { hx with degB := hx.degB.mono (by exact_mod_cast h) }

lemma Valid.off (hx : Valid a x) (hz : atPoint z x = 0) :
    Gr (low p) (-1) 0 (change p (s+1) (shift z) x) := by
  have he := hx.localB z
  rw [fixed,RingHom.comp_apply,hz,map_zero,sub_zero] at he
  exact he

omit [Fact p.Prime] in
lemma flat (x : Expr α p s K) : Gr (low p) 0 0 x := by
  intro j
  simp only [zero_mul,add_zero]
  refine Bound.by_var _ ?_
  intro i
  simp [low,place]

lemma valid_var (i : α) : Valid 1 (vars p (s+1) K i) := by
  refine ⟨?_,?_,?_⟩
  · rw [Nat.cast_one]
    exact Gr.indet (u := fun _ => 1) i
  · exact Gr.indet (u := fun _ => 0) i
  intro z
  rw [around,shift,change_run,fixed,RingHom.comp_apply,atPoint,change_run,add_sub_cancel_right]
  exact Gr.indet (u := fun _ => -1) i

lemma valid_int (b : ℤ) : Valid 0 (b : Expr α p s K) := by
  refine ⟨?_,Gr.int _ zero_le_one b,?_⟩
  · rw [Nat.cast_zero]
    exact Gr.int _ le_rfl b
  intro z
  rw [map_intCast,map_intCast,sub_self]
  exact Gr.zero _ _ _ _ _

lemma valid_zero (a : ℕ) : Valid a (0 : Expr α p s K) := by
  simpa using (valid_int (α := α) (s := s) (K := K) (p := p) 0).mono (Nat.zero_le a)

lemma valid_one : Valid 0 (1 : Expr α p s K) := by
  simpa using valid_int (α := α) (s := s) (K := K) (p := p) 1

variable [CharP K p] [Infinite K]
lemma Valid.add (hx : Valid a x) (hy : Valid a y) : Valid a (x+y) := by
  refine ⟨hx.degB.add hy.degB le_rfl,hx.enB.add hy.enB zero_le_one,?_⟩
  intro z
  rw [map_add,map_add,add_sub_add_comm]
  exact (hx.localB z).add (hy.localB z) le_rfl

lemma Valid.sub (hx : Valid a x) (hy : Valid a y) : Valid a (x-y) := by
  refine ⟨hx.degB.sub hy.degB le_rfl,hx.enB.sub hy.enB zero_le_one,?_⟩
  intro z
  rw [map_sub,map_sub,sub_sub_sub_comm]
  exact (hx.localB z).sub (hy.localB z) le_rfl

lemma Valid.mul (hx : Valid a x) (hy : Valid b y) : Valid (a+b) (x*y) := by
  refine ⟨?_,?_,?_⟩
  · rw [Nat.cast_add]
    exact hx.degB.mul hy.degB le_rfl
  · simpa using hx.enB.mul hy.enB zero_le_one
  intro z
  rw [map_mul,map_mul,show around z x * around z y - fixed z x * fixed z y =
    (around z x-fixed z x)*around z y + fixed z x*(around z y-fixed z y) by ring]
  apply Gr.add _ _ le_rfl
  · simpa using (hx.localB z).mul (flat _) le_rfl
  simpa using (flat _).mul (hy.localB z) le_rfl

lemma Valid.pow (hx : Valid a x) (r : ℕ) : Valid (a*r) (x^r) := by
  induction r with
  | zero => rw [pow_zero,mul_zero]; exact valid_one
  | succ r ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul hx

lemma valid_sum {t : Finset ι} {P : ι → Expr α p s K} (h : ∀ i ∈ t, Valid a (P i)) :
    Valid a (∑ i ∈ t, P i) := by
  induction t using Finset.induction_on with
  | empty => rw [sum_empty]; exact valid_zero a
  | @insert i t hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma valid_prod {t : Finset ι} {P : ι → Expr α p s K} {d : ι → ℕ}
    (h : ∀ i ∈ t, Valid (d i) (P i)) : Valid (∑ i ∈ t,d i) (∏ i ∈ t,P i) := by
  induction t using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty]; exact valid_one
  | @insert i t hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

abbrev ZPoly (α : Type) := MvPolynomial α ℤ

def evalZ (x : α → A) : ZPoly α →+* A := eval₂Hom (Int.castRingHom A) x

def readW (p s : ℕ) [Fact p.Prime] (K : Type) [Field K] : ZPoly α →+* Expr α p s K :=
  evalZ (vars p (s+1) K)

omit [CharP K p] [Infinite K] in
lemma map_evalZ {R : Type} [CommRing R] (φ : A →+* R) (x : α → A) (P : ZPoly α) :
    φ (evalZ x P) = evalZ (φ ∘ x) P := by
  rw [evalZ,map_eval₂Hom,evalZ]
  have h : φ.comp (Int.castRingHom A) = Int.castRingHom R := by ext; simp
  rw [h]
  rfl

omit [CharP K p] [Infinite K] in
lemma evalZ_specialize (P : ZPoly α) (x : α → ℤ) :
    evalZ (fun i => (x i : A)) P = ↑(eval x P) := by
  have he := map_evalZ (Int.castRingHom A) x P
  have ht : (Int.castRingHom ℤ) = RingHom.id ℤ := by ext; simp
  rw [evalZ,ht] at he
  exact he.symm

def pointZ (p s : ℕ) [Fact p.Prime] (K : Type) [Field K] (x : α → ℤ) : Points α p s K :=
  fun i => x i

omit [CharP K p] [Infinite K] in
lemma at_read (x : α → ℤ) (P : ZPoly α) :
    atPoint (pointZ p s K x) (readW p s K P) = ↑(eval x P) := by
  rw [readW,map_evalZ,← evalZ_specialize]
  have he : atPoint (pointZ p s K x) ∘ vars p (s+1) K = (fun i => (x i : W p (s+1) K)) :=
    funext fun i => change_run (RingHom.id K) (pointZ p s K x) i
  rw [he]

lemma valid_read {P : ZPoly α} (h : P.totalDegree ≤ a) :
    Valid a (readW p s K P) := by
  rw [← support_sum_monomial_coeff P,map_sum]
  apply valid_sum
  intro x hx
  rw [readW,evalZ,eval₂Hom_monomial,Int.coe_castRingHom,Finsupp.prod]
  have hh := valid_prod (t := x.support)
    (fun i _ => (valid_var i (p := p) (s := s) (K := K)).pow (x i))
  refine ((valid_int _).mul hh).mono ?_
  simp only [zero_add,one_mul]
  exact (Finset.le_sup (f := fun y => Finsupp.sum y (fun _ e => e)) hx).trans h

omit [CharP K p] [Infinite K] in
lemma base_read (P : ZPoly α) :
    (readW p s K P).coeff 0 =
      evalZ (fun i => X (i,(0 : Fin (s+1))) : α → Scalar α s K) P := by
  rw [← base_apply,readW,map_evalZ]
  rfl

lemma valid_fill [Fintype Q] {g : Expr α p s K} {y : Tuple H α p s K}
    (hv : ∀ i, Valid a (v i)) (hu : ∀ j, Valid a (u j)) (hg : Valid a g)
    (hy : ∀ i, Valid a (y i)) (i : ι) : Valid (a+a) (fill c v u g y i) := by
  by_cases h : i ∈ Set.range c.row
  · obtain ⟨r,rfl⟩ := h
    rw [fill,inside]
    refine Valid.add (valid_sum ?_) (hg.mul (hy _))
    intro j _
    apply Valid.mul _ (hu j)
    unfold entry
    cases c.col r j
    · exact valid_zero _
    exact hv _
  rw [fill,untouched _ _ _ h]
  exact (hv i).mono (Nat.le_add_right ..)

def readTuple (p s : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (V : ι → ZPoly α) : Tuple ι α p s K := readW p s K ∘ V

def values (V : ι → ZPoly α) (x : α → ℤ) := eval x ∘ V

def Fits [Fintype Q] (c : Chart ι H Q) (V : ι → ZPoly α) (U : Q → ZPoly α)
    (G : ZPoly α) (Y : H → ZPoly α) (x : α → ℤ) :=
  fill c (values V x) (values U x) (eval x G) (values Y x) = values V x

omit [CharP K p] [Infinite K] in
lemma read_tuple_at (V : ι → ZPoly α) (x : α → ℤ) :
    atPoint (pointZ p s K x) ∘ readTuple p s K V = pointZ p s K (values V x) :=
  funext fun i => at_read x (V i)

variable {V : ι → ZPoly α} {U : Q → ZPoly α} {G : ZPoly α} {Y : H → ZPoly α}
variable [Fintype Q]

omit [CharP K p] [Infinite K] in
lemma at_fill {x : α → ℤ} (h : Fits c V U G Y x) :
    atPoint (pointZ p s K x) ∘
      fill c (readTuple p s K V) (readTuple p s K U) (readW p s K G) (readTuple p s K Y) =
    atPoint (pointZ p s K x) ∘ readTuple p s K V := by
  rw [map_fill,read_tuple_at,read_tuple_at,read_tuple_at,at_read]
  have he := map_fill c (Int.castRingHom (W p (s+1) K)) (values V x) (values U x)
    (eval x G) (values Y x)
  rw [show fill _ _ _ _ _ = _ from h] at he
  exact he.symm

omit [Fintype Q] [CharP K p] [Infinite K] in
lemma specialize_subst (V : ι → ZPoly α) (x : α → ℤ) (f : Scalar ι s K) :
    run (RingHom.id K) (pointZ p s K x) (subst (readTuple p s K V) f) =
    run (RingHom.id K) (pointZ p s K (values V x)) f := by
  let L := run (RingHom.id K) (pointZ p s K x)
  have hC : L.comp C = RingHom.id K := RingHom.ext (run_C _ _)
  change L (run C (readTuple p s K V) f) = _
  rw [run_nat,hC]
  exact congrArg (fun v => run (RingHom.id K) v f) (read_tuple_at _ _)

theorem pattern {D : ℤ} {N r : ℕ}
    (hf : Bound (deg p) D f) (hu : Uniform c p b f)
    (hr : (s+1)*N + r ≤ b)
    (hv : ∀ i, (V i).totalDegree ≤ a) (ht : ∀ j, (U j).totalDegree ≤ a)
    (hg : G.totalDegree ≤ a) (hy : ∀ i, (Y i).totalDegree ≤ a) :
    ∃ Φ : Scalar α s K, Bound (deg p) (((a+a:ℕ):ℤ)*D) Φ ∧ Bound (en p) (s*D) Φ ∧
      (readW p s K G).coeff 0 ^ r ∣ Φ ∧
      ∀ x, Fits c V U G Y x → High (pointZ p s K x) ((N:ℤ)+1)
        (subst (readTuple p s K V) f - Φ) := by
  let v := readTuple p s K V
  let B := fill c v (readTuple p s K U) (readW p s K G) (readTuple p s K Y)
  have hv' (i) : Valid a (v i) := valid_read (hv i)
  have hb (i) : Valid (a+a) (B i) := valid_fill hv' (fun j => valid_read (ht j))
    (valid_read hg) (fun j => valid_read (hy j)) i
  have hd (i) : Valid (a+a) ((v-B) i) := ((hv' i).mono (Nat.le_add_right _ _)).sub (hb i)
  refine ⟨cutAt N B (v-B) f,cut_degree hf (by positivity) (fun i => (hb i).degB)
    (fun i => (hd i).degB) N,cut_energy (energy_of_degree hf) (fun i => (hb i).enB)
    (fun i => (hd i).enB) N,cut_divisor hu _ _ _ _ hr _,?_⟩
  intro x hx
  have he (i) : atPoint (pointZ p s K x) ((v-B) i) = 0 := by
    rw [Pi.sub_apply,map_sub,sub_eq_zero]
    exact (congrFun (at_fill (p := p) (s := s) (K := K) hx) i).symm
  have hj := discarded (fun i => (hd i).off (he i)) N B f
  rw [add_sub_cancel] at hj
  exact hj
end
end IntegralExpressions
