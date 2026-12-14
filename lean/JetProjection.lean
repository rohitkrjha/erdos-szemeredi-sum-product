import JetElimination

/- Project high-index points to a bounded-degree exceptional set in the base variables. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace JetProjection
noncomputable section
open Classical Finset MvPolynomial WittTools WittGrading PivotEnergy WittEvaluation SignedWeights JetBounds
open SlotCounts (Slot Expn)
open WittTangents RootJets JetElimination
open Finsupp (weight)
variable {ι K : Type} [Field K] {p s n a : ℕ} [Fact p.Prime]
variable {f g : Scalar ι s K} {d e b : ℤ} {Y : Set (Slot ι s)}
variable {S : Set (Points ι p s K)} {k l : Fin (s+1)}

def enlarge (a m : ℕ) := 2*(m+1) * cost a m

omit [Fact p.Prime] in
lemma arithmetic (c m : ℕ) (q : ℤ) (hq : 0 ≤ q) (hp : 2*c ≤ p) :
    p*q ≤ (2*((m:ℤ)+1)) * (p*q - c*q) - m*(p*q) := by
  have he : (2:ℤ)*c ≤ p := by exact_mod_cast hp
  have ht := mul_le_mul_of_nonneg_right he
    (show 0 ≤ ((m:ℤ)+1)*q by positivity)
  linarith

variable [CharP K p] [Infinite K] [Fintype ι] [PerfectRing K p]
lemma descend (hs : l.val = k.val + 1)
    (h : Live S ∅ (a*(p:ℤ)^l.val) ((p:ℤ)^l.val) f)
    (hp : 2*cost a (Fintype.card ι) ≤ p) :
    ∃ g, Live S ∅ ((enlarge a (Fintype.card ι):ℤ)*(p:ℤ)^k.val) ((p:ℤ)^k.val) g := by
  obtain ⟨g,hg⟩ := remove_level hs h Finset.univ
  let m := Fintype.card ι
  let r := 2*(m+1)
  have hG : Live S (level Finset.univ l) ((r:ℤ)*(cost a m * (p:ℤ)^l.val))
      ((r:ℤ)*((p:ℤ)^l.val - cost a m * (p:ℤ)^k.val)) (g^r) :=
    ⟨pow_ne_zero _ hg.nz,hg.degree.pow _,fun z hz => (hg.high z hz).pow r,hg.killed.pow _⟩
  have hy (i : ι) : (i,l) ∈ level Finset.univ l := ⟨i,Finset.mem_univ _,rfl⟩
  obtain ⟨u,hu⟩ := remove_base hG hy Finset.univ
  have hu0 (i) : T p (i,0) u = 0 := hu.killed _ (.inl ⟨i,Finset.mem_univ _,rfl⟩)
  obtain ⟨v,rfl⟩ := root hu0
  refine ⟨v,⟨fun hv => hu.nz (by rw [hv,zero_pow (Fact.out : Nat.Prime p).ne_zero]),
    unpower (p := p) (hu.degree.mono ?_),fun z hz => unpower_high ((hu.high z hz).mono ?_),
    fun _ hy => False.elim (Set.notMem_empty _ hy)⟩⟩
  · apply le_of_eq
    simp only [hs,pow_succ,r,m,enlarge,Nat.cast_mul]
    ring
  · simp only [hs,pow_succ',r,m,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    exact arithmetic _ _ _ (by positivity) hp

noncomputable def cap (m : ℕ) : ℕ → ℕ → ℕ
  | 0,a => a
  | n+1,a => max (2*cost a m) (cap m n (enlarge a m))

lemma descend_all (hn : n ≤ s)
    (h : Live S ∅ (a*(p:ℤ)^n) ((p:ℤ)^n) f)
    (hp : cap (Fintype.card ι) n a < p) :
    ∃ g, Live S ∅ (cap (Fintype.card ι) n a) 1 g := by
  induction n generalizing a f with
  | zero => exact ⟨f,by simpa [cap] using h⟩
  | succ n ih =>
    rw [cap, max_lt_iff] at hp
    obtain ⟨g,hg⟩ := descend (k := ⟨n,by omega⟩) (l := ⟨n+1,by omega⟩) rfl h hp.1.le
    obtain ⟨t,ht⟩ := ih (by omega) hg hp.2
    exact ⟨t,ht.mono (by rw [cap]; exact_mod_cast le_max_right _ _) le_rfl⟩

omit [CharP K p] [Infinite K] [Fintype ι] [PerfectRing K p] in
lemma base_only (hf : Bound (deg p) a f) (hp : a < p) {x : Expn ι s}
    (hx : x ∈ f.support) (i : Slot ι s) (hi : i ∈ x.support) : i.2 = 0 := by
  have he := hf x hx
  rw [w_deg] at he
  have hw : weight (SlotCounts.wt p) x ≤ a := by exact_mod_cast he
  by_contra hn
  have h₀ : 1 ≤ i.2.val := Nat.one_le_iff_ne_zero.mpr (by simpa using hn)
  have hi' : 1 ≤ x i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  apply hp.not_ge
  refine le_trans ?_ hw
  rw [Finsupp.weight_apply,Finsupp.sum]
  apply le_trans _ (single_le_sum (f := fun j => x j • SlotCounts.wt p j)
    (fun _ _ => Nat.zero_le _) hi)
  rw [smul_eq_mul,SlotCounts.wt]
  have hpos := (Fact.out : Nat.Prime p).pos
  exact (show p ≤ p^i.2.val by simpa using Nat.pow_le_pow_right hpos h₀).trans
    (Nat.le_mul_of_pos_left _ hi')

omit [CharP K p] [Infinite K] [Fintype ι] [PerfectRing K p] in
lemma collapse (hf : Bound (deg p) a f) (hp : a < p) :
    ∃ F : MvPolynomial ι K, F.totalDegree ≤ a ∧ rename (fun i => (i,(0:Fin (s+1)))) F = f := by
  refine ⟨rename Prod.fst f,(totalDegree_rename_le ..).trans ?_,?_⟩
  · rw [totalDegree]
    apply Finset.sup_le
    intro x hx
    have he := hf _ hx
    rw [w_deg] at he
    apply le_trans _ (show weight (SlotCounts.wt p) x ≤ a by exact_mod_cast he)
    rw [Finsupp.weight_apply,Finsupp.sum,Finsupp.sum]
    exact sum_le_sum fun i _ => by rw [SlotCounts.wt,base_only hf hp hx i (by assumption),
      Fin.val_zero,pow_zero,smul_eq_mul,mul_one]
  rw [rename_rename,← support_sum_monomial_coeff f,map_sum]
  apply sum_congr rfl
  intro x hx
  rw [rename_monomial]
  apply congrArg (fun d => monomial d _)
  refine Eq.trans (Finsupp.mapDomain_congr (g := id) ?_) Finsupp.mapDomain_id
  intro i hi
  exact Prod.ext rfl (base_only hf hp hx _ hi).symm

theorem project (hf : Bound (deg p) (a*(p:ℤ)^s) f) (hn : f ≠ 0)
    (hp : cap (Fintype.card ι) s a < p) :
    ∃ F : MvPolynomial ι K, F ≠ 0 ∧ F.totalDegree ≤ cap (Fintype.card ι) s a ∧
    ∀ z : Points ι p s K, High z ((p:ℤ)^s) f → eval (fun i => (z i).coeff 0) F = 0 := by
  let Z : Set (Points ι p s K) := {z | High z ((p:ℤ)^s) f}
  have h : Live Z ∅ (a*(p:ℤ)^s) ((p:ℤ)^s) f :=
    ⟨hn,hf,fun _ hz => hz,fun _ h0 => False.elim (Set.notMem_empty _ h0)⟩
  obtain ⟨g,hg⟩ := descend_all le_rfl h hp
  obtain ⟨F,hF,hgF⟩ := collapse hg.degree hp
  refine ⟨F,fun he => hg.nz (by rw [← hgF,he,map_zero]),hF,?_⟩
  intro z hz
  have hv := (hg.high z hz).vanish (by decide)
  rw [← hgF,run,eval₂Hom_rename] at hv
  exact hv
end
end JetProjection
