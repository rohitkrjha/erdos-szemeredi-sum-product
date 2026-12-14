import TransformedGrid
import IntegerRows

/- A uniform degree test for sums in the arithmetic frame. -/
set_option autoImplicit false
set_option maxHeartbeats 680000

namespace FrameVectors
noncomputable section
open Classical Finset MvPolynomial DegreeCalculus PolynomialSamples TransformedGrid
open SmallBasis IntegerRows IntegralTraces

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι]
variable {b : ι → F} {E : Finset F} {H : ℝ} {D B : ℕ}

def decode (b : ι → F) : Vec ι →ₗ[ℚ] F where
  toFun := combo b
  map_add' := by intro c d; simp [combo,add_smul,sum_add_distrib]
  map_smul' := by intro t c; simp [combo,smul_sum,mul_smul]

def coords (b : ι → F) := (decode b).leftInverse

lemma left (hb : Frame b E H) (c : Vec ι) : coords b (decode b c) = c :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (combo_inj hb.independent)) c

lemma right (hb : Frame b E H) {x : F} (hx : x ∈ spanOf b) : decode b (coords b x) = x := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hx
  change decode b c = x at hc
  rw [← hc,left hb]

def transforms (b : ι → F) : Maps ι :=
  fun i => (coords b).comp ((LinearMap.mul ℚ F (b i)).comp (decode b))

lemma action (hb : Frame b E H) (i : ι) (v : Vec ι) :
    decode b (transforms b i v) = b i * decode b v :=
  right hb (hb.closed i _ (combo_mem b v))

lemma good [DecidableEq ι] (hb : Frame b E H) : Good (transforms b) := by
  intro v hv
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  apply Fintype.linearIndependent_iff.mpr
  intro c he
  change ∑ i, c i • transforms b i v = 0 at he
  have ha := congrArg (decode b) he
  rw [map_sum,map_zero] at ha
  simp only [map_smul,action hb] at ha
  have hm : decode b c * decode b v = 0 := by
    change (∑ i, c i • b i) * decode b v = 0
    simpa only [sum_mul,smul_mul_assoc] using ha
  have hn : decode b v ≠ 0 := fun he => hv (by rw [← left hb v,he,map_zero])
  have hz := (mul_eq_zero.mp hm).resolve_right hn
  have h : c = 0 := by rw [← left hb c,hz,map_zero]
  exact fun i => congrFun h i

def entry (b : ι → F) (D : ℕ) (x : F) := coords b ((D:F)*x)

lemma recover (hb : Frame b E H) (D : ℕ) {x : F} (hx : x ∈ E) :
    decode b (entry b D x) = (D:F)*x := by
  apply right hb
  simpa [nsmul_eq_mul] using (spanOf b).toAddSubmonoid.nsmul_mem (hb.covers _ hx) D

lemma entry_inj (hb : Frame b E H) (hd : 0 < D) :
    Set.InjOn (entry b D) E := by
  intro x hx y hy he
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne' : (D:F) ≠ 0)
  rw [← recover hb D hx,← recover hb D hy,he]

lemma entry_grid (hb : Frame b E H) (D : ℕ) {z : ι → F} (hz : ∀ i, z i ∈ E) :
    grid (transforms b) (fun i => entry b D (z i)) = coords b (value b D z) := by
  unfold grid value
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  change coords b (b i * decode b (entry b D (z i))) = _
  rw [recover hb D (hz i)]

def FieldTests (b : ι → F) (D : ℕ) (E : Finset F) (B : ℕ) :=
  ∀ p : MvPolynomial ι ℚ, p.totalDegree ≤ B →
    (∀ z, (∀ i, z i ∈ E) → eval (coords b (value b D z)) p = 0) → p = 0

theorem field_tests (ι : Type) [Fintype ι] [DecidableEq ι] (B : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (F : Type) [Field F] [NumberField F] (E : Finset F)
      (b : ι → F) (H : ℝ) (D : ℕ), Frame b E H → 0 < D → N ≤ E.card → FieldTests b D E B := by
  obtain ⟨N,hn,hN⟩ := large_tests ι B
  refine ⟨N,hn,?_⟩
  intro F _ _ E b H D hb hd hc p hp hz
  apply hN (E.image (entry b D)) (by rw [card_image_iff.mpr (entry_inj hb hd)]; exact hc)
    _ (good hb) p hp
  intro f hf
  choose z hz1 hz2 using fun i => mem_image.mp (hf i)
  rw [← show (fun i => entry b D (z i)) = f from funext hz2,entry_grid hb D hz1]
  exact hz _ hz1

lemma solve_coords {x : F} {a : ι → ℤ} {q : ℤ} {L : ℝ}
    (hb : Frame b E H) (ha : Represents b x a q L) :
    (fun i => (a i:ℚ)) = (q:ℚ) • coords b x := by
  have hh : decode b (fun i => (a i:ℚ)) = (q:ℚ) • x := by
    change (∑ i, (a i:ℚ) • b i) = _
    simpa only [Algebra.smul_def,map_intCast] using ha.2.1
  rw [← map_smul,← hh,left hb]
end
end FrameVectors
