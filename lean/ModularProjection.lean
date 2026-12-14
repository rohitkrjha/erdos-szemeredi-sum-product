import IntegerDivisors

/- The additive extension argument replaces all local slopes by ordinary integers, with one modulus per pattern. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ModularProjection
noncomputable section
open Classical Finset NumberField IsDedekindDomain ResidueSupport LocalSumProduct
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {E : Finset F} {x y : F}
variable {d n M : ℕ} {C θ W : ℝ} {v : Place F} {S U : Finset (Place F)}
variable {r : Place F → ℕ} {R : Place F → Finset F}
open IntegerDivisors

abbrev Clock (m : ℕ) := AddCircle (m:ℚ)
def tick (m : ℕ) (z : ℤ) : Clock m := ↑(z:ℚ)
variable {m : ℕ} {a b : ℤ} {G : Type} [AddCommGroup G]

lemma tick_add (m : ℕ) (a b : ℤ) : tick m (a+b) = tick m a + tick m b := by
  simp [tick]
lemma tick_sub (m : ℕ) (a b : ℤ) : tick m (a-b) = tick m a - tick m b := by
  simp [tick]
lemma tick_zsmul (m : ℕ) (a b : ℤ) : tick m (a*b) = a • tick m b := by
  unfold tick
  rw [← AddCircle.coe_zsmul,zsmul_eq_mul,Int.cast_mul]

lemma tick_zero : tick m a = 0 ↔ (m:ℤ) ∣ a := by
  rw [tick,AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul]
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    rw [mul_comm]
    exact_mod_cast h.symm
  rintro ⟨k,rfl⟩
  exact ⟨k,by push_cast;ring⟩

lemma tick_eq (g : G) (h : m = addOrderOf g) (he : a • g = b • g) :
    tick m a = tick m b := by
  rw [← sub_eq_zero,← tick_sub,tick_zero,h,addOrderOf_dvd_iff_zsmul_eq_zero,sub_smul,he,sub_self]

lemma extension (hm : 0 < m) (g : G) (h : m = addOrderOf g) :
    ∃ φ : G →+ Clock m, ∀ z : ℤ, φ (z • g) = tick m z := by
  let S := AddSubgroup.zmultiples g
  have rep : ∀ x : S, ∃ n : ℤ, n • g = (x:G) := fun x =>
    AddSubgroup.mem_zmultiples_iff.mp x.property
  choose N hN using rep
  let f : S →+ Clock m :=
    { toFun := fun x => tick m (N x)
      map_zero' := by
        apply tick_zero.mpr
        rw [h,addOrderOf_dvd_iff_zsmul_eq_zero,hN]
        rfl
      map_add' := by
        intro x y
        rw [← tick_add]
        apply tick_eq g h
        rw [add_smul,hN,hN,hN]
        rfl }
  let _ : Fact (0 < (m:ℚ)) := ⟨by positivity⟩
  have inj := (Module.Baer.of_divisible (AddCircle (m:ℚ))).injective
  obtain ⟨ψ,hψ⟩ := inj.out S.subtype.toIntLinearMap
    (show Function.Injective S.subtype from Subtype.val_injective) f.toIntLinearMap
  refine ⟨ψ.toAddMonoidHom,?_⟩
  intro z
  let x : S := ⟨z • g,AddSubgroup.mem_zmultiples_iff.mpr ⟨z,rfl⟩⟩
  exact (hψ x).trans (tick_eq g h (hN x))

lemma torsion {t : Clock m} (hm : 0 < m) (h : m • t = 0) :
    ∃ z : ℤ, 0 ≤ z ∧ z < m ∧ t = tick m z := by
  obtain ⟨q,rfl⟩ := QuotientAddGroup.mk_surjective t
  change m • (↑q : AddCircle (m:ℚ)) = 0 at h
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n,he⟩ := h
  rw [zsmul_eq_mul,nsmul_eq_mul,mul_comm] at he
  have hn : (n:ℚ) = q := mul_left_cancel₀ (by positivity : (m:ℚ) ≠ 0) he
  subst q
  have hp : (0:ℤ) < m := by positivity
  refine ⟨n % m,Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp,?_⟩
  change tick m n = tick m (n % m)
  rw [← sub_eq_zero,← tick_sub,tick_zero,Int.emod_def]
  exact ⟨n/m,by ring⟩

abbrev Fam (F : Type) [Field F] [NumberField F] := Place F → F

def Allowed (S : Finset (Place F)) (f : Fam F) :=
  ∀ v ∈ S, valAt v (f v) ≤ 1

def kernel (S : Finset (Place F)) (r : Place F → ℕ) : AddSubgroup (Fam F) where
  carrier := {f | ∀ v ∈ S, valAt v (f v) ≤ WithZero.exp (-(r v:ℤ))}
  zero_mem' := by
    intro v _
    rw [Pi.zero_apply,map_zero]
    exact zero_le
  add_mem' := by
    intro f g hf hg v hv
    exact (valAt v).map_add_le (hf v hv) (hg v hv)
  neg_mem' := by
    intro f hf v hv
    rw [Pi.neg_apply,Valuation.map_neg]
    exact hf v hv

def reduce (S : Finset (Place F)) (r : Place F → ℕ) : Fam F →+ (Fam F ⧸ kernel S r) :=
  QuotientAddGroup.mk' (kernel S r)

def modulus (S : Finset (Place F)) (r : Place F → ℕ) : ℕ :=
  addOrderOf (reduce S r 1)

lemma reduces {f : Fam F} : reduce S r f = 0 ↔
    ∀ v ∈ S, valAt v (f v) ≤ WithZero.exp (-(r v:ℤ)) :=
  QuotientAddGroup.eq_zero_iff _

lemma modulus_dvd : modulus S r ∣ m ↔
    ∀ v ∈ S, valAt v (m:F) ≤ WithZero.exp (-(r v:ℤ)) := by
  rw [modulus,addOrderOf_dvd_iff_nsmul_eq_zero,← map_nsmul,reduces]
  simp only [Pi.smul_apply,Pi.one_apply,nsmul_eq_mul,mul_one]

lemma modulus_small (S : Finset (Place F)) (r : Place F → ℕ) :
    modulus S r ∣ divisor S r := modulus_dvd.mpr fun v hv => divisor_bound v hv r

lemma modulus_pos (S : Finset (Place F)) (r : Place F → ℕ) :
    0 < modulus S r := Nat.pos_of_dvd_of_pos (modulus_small S r) (divisor_pos S r)

lemma log_modulus (S : Finset (Place F)) (r : Place F → ℕ) :
    Real.log (modulus S r) ≤ wt S r := by
  rw [← log_divisor]
  exact Real.log_le_log (Nat.cast_pos.mpr (modulus_pos _ _))
    (Nat.cast_le.mpr (Nat.le_of_dvd (divisor_pos _ _) (modulus_small _ _)))

lemma modulus_kills {f : Fam F} (h : Allowed S f) :
    modulus S r • reduce S r f = 0 := by
  rw [← map_nsmul,reduces]
  intro v hv
  rw [Pi.smul_apply,nsmul_eq_mul,map_mul]
  apply le_trans (mul_le_of_le_one_right zero_le (h v hv))
  exact modulus_dvd.mp (dvd_refl _) v hv

structure Projection (S : Finset (Place F)) (r : Place F → ℕ)
    (φ : Fam F →+ Clock (modulus S r)) : Prop where
  scalar : ∀ z : ℤ, φ (z • (1 : Fam F)) = tick (modulus S r) z
  kernel_le : ∀ f, f ∈ kernel S r → φ f = 0
  repr : ∀ f, Allowed S f → ∃ z : ℤ,
    0 ≤ z ∧ z < modulus S r ∧ φ f = tick (modulus S r) z

lemma project (S : Finset (Place F)) (r : Place F → ℕ) :
    ∃ φ, Projection S r φ := by
  obtain ⟨ψ,hψ⟩ := extension (modulus_pos S r) (reduce S r 1) rfl
  refine ⟨ψ.comp (reduce S r),?_,?_,?_⟩
  · intro z
    rw [AddMonoidHom.comp_apply,map_zsmul,hψ]
  · intro f hf
    rw [AddMonoidHom.comp_apply,reduces.mpr hf,map_zero]
  intro f hf
  apply torsion (modulus_pos S r)
  rw [AddMonoidHom.comp_apply,← map_nsmul,modulus_kills hf,map_zero]

variable {φ : Fam F →+ Clock (modulus S r)}

lemma Projection.equal (h : Projection S r φ) {f g : Fam F}
    (he : ∀ v ∈ S, Near (valAt v) (r v) (f v) (g v)) : φ f = φ g := by
  rw [← sub_eq_zero,← map_sub]
  exact h.kernel_le (f-g) he

lemma Projection.residues (h : Projection S r φ) :
    ∃ t : Fam F → ℤ, (∀ f, 0 ≤ t f ∧ t f < modulus S r) ∧
      ∀ f, Allowed S f → φ f = tick (modulus S r) (t f) := by
  have ex : ∀ f, ∃ z : ℤ, (0 ≤ z ∧ z < modulus S r) ∧
      (Allowed S f → φ f = tick (modulus S r) z) := by
    intro f
    by_cases hf : Allowed S f
    · obtain ⟨z,h1,h2,he⟩ := h.repr _ hf
      exact ⟨z,⟨h1,h2⟩,fun _ => he⟩
    · exact ⟨0,⟨le_rfl,by exact_mod_cast modulus_pos S r⟩,fun a => (hf a).elim⟩
  choose t ht using ex
  exact ⟨t,fun f => (ht f).1,fun f => (ht f).2⟩

lemma tick_sum {ι : Type} (m : ℕ) (I : Finset ι) (f : ι → ℤ) :
    tick m (∑ i ∈ I, f i) = ∑ i ∈ I, tick m (f i) := by
  let h : ℤ →+ Clock m :=
    { toFun := tick m
      map_zero' := tick_zero.mpr (dvd_zero _)
      map_add' := tick_add m }
  exact map_sum h f I

/-- A single choice of integer representatives works for all row equations. -/
theorem slopes {ι : Type} [Fintype ι] (S : Finset (Place F)) (r : Place F → ℕ)
    (u : ι → Fam F) (hu : ∀ j, Allowed S (u j)) :
    ∃ (w : ι → ℤ) (t : Fam F → ℤ),
      (∀ j, 0 ≤ w j ∧ w j < modulus S r) ∧
      (∀ f, 0 ≤ t f ∧ t f < modulus S r) ∧
      ∀ (f : Fam F), Allowed S f → ∀ (a b : ℤ) (c : ι → ℤ),
        (∀ v ∈ S, Near (valAt v) (r v) (a + ∑ j, (c j:F)*u j v) ((b:F)*f v)) →
        (modulus S r:ℤ) ∣ a + ∑ j, c j * w j - b * t f := by
  obtain ⟨φ,hφ⟩ := project S r
  obtain ⟨t,ht,he⟩ := hφ.residues
  refine ⟨fun j => t (u j),t,fun j => ht _,ht,?_⟩
  intro f hf a b c h
  have eq : φ (a • (1 : Fam F) + ∑ j, c j • u j) = φ (b • f) := by
    apply hφ.equal
    intro v hv
    simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,Finset.sum_apply]
    simp only [zsmul_eq_mul,mul_one]
    exact h v hv
  rw [map_add,hφ.scalar,map_sum,map_zsmul,he f hf] at eq
  rw [← tick_zero,tick_sub,sub_eq_zero,tick_add,tick_sum,tick_zsmul,← eq]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [tick_zsmul,map_zsmul,he _ (hu j)]

lemma overall {ι : Type} (T : ι → Finset (Place F)) (hc : ∀ v ∈ S, ∃ i, v ∈ T i)
    (r : Place F → ℕ) (hd : Module.finrank ℚ F ≤ d)
    (hm : 0 < m) (h : ∀ i, modulus (T i) r ∣ m) : wt S r ≤ d*Real.log m := by
  apply common_bound hm hd
  intro v hv
  obtain ⟨i,hi⟩ := hc v hv
  exact modulus_dvd.mp (h i) v hi

end
end ModularProjection
