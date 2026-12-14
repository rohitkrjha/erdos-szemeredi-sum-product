import Mathlib

/- A single integral matrix witnesses eventual injectivity of
a natural family of endomorphisms. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
namespace IntegralTransfer
noncomputable section
open Classical Finset Filter
open scoped Matrix

variable {α K M : Type} [Fintype α] [Field K] [AddCommGroup M]

structure Natural (α : Type) where
  act : ∀ (M : Type) [AddCommGroup M], (α → M) →+ (α → M)
  maps : ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (φ : M →+ N) (x : α → M) (i : α), act N (φ ∘ x) i = φ (act M x i)

def witness (T : Natural α) : Matrix α α ℤ :=
  Matrix.of fun i j => T.act ℤ (Pi.single j 1) i

def bound (T : Natural α) : ℕ := (witness T).det.natAbs

lemma matrix (T : Natural α) (v : α → K) :
    (Int.castRingHom K).mapMatrix (witness T) *ᵥ v = T.act K v := by
  let φ (j : α) : ℤ →+ K := AddMonoidHom.mk' (fun n => (n:K)*v j)
    (by intro a b; rw [Int.cast_add,add_mul])
  have he : ∑ j, φ j ∘ (Pi.single j (1:ℤ) : α → ℤ) = v := by
    funext i
    rw [Finset.sum_apply,sum_eq_single_of_mem i (mem_univ _)]
    · simp [φ]
    intro j _ hj
    simp [Pi.single_eq_of_ne (Ne.symm hj)]
  conv_rhs => rw [← he,map_sum]
  funext i
  rw [Finset.sum_apply,Matrix.mulVec,dotProduct]
  apply sum_congr rfl
  intro j _
  rw [T.maps]
  rfl

lemma det_ne (T : Natural α) (h : ∀ v, T.act ℝ v = 0 → v = 0) :
    (witness T).det ≠ 0 := by
  intro he
  have hz : ((Int.castRingHom ℝ).mapMatrix (witness T)).det = 0 := by
    rw [← RingHom.map_det,he,map_zero]
  obtain ⟨v,hv,hh⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  rw [matrix] at hh
  exact hv (h v hh)

lemma in_field (T : Natural α) (h : ∀ v, T.act ℝ v = 0 → v = 0)
    {p : ℕ} [CharP K p] (hp : bound T < p) {v : α → K} (hv : T.act K v = 0) : v = 0 := by
  rw [← matrix] at hv
  apply Matrix.eq_zero_of_mulVec_eq_zero _ hv
  rw [← RingHom.map_det,Int.coe_castRingHom,Ne,CharP.intCast_eq_zero_iff K p,
    ← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact fun hh => hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (det_ne T h)) hh)

theorem inject (T : Natural α) (h : ∀ v, T.act ℝ v = 0 → v = 0)
    (K : Type) [Field K] {p : ℕ} [CharP K p] (hp : bound T < p)
    [Module K M] {v : α → M} (hv : T.act M v = 0) : v = 0 := by
  funext i
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro φ
  have hz : T.act K (φ ∘ v) = 0 := by
    funext j
    refine (T.maps φ.toAddMonoidHom v j).trans ?_
    rw [hv]
    exact map_zero _
  exact congrFun (in_field T h hp hz) i

end
end IntegralTransfer
