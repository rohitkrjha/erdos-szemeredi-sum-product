import JetTranslation
import ArrayActions

/- Recovering a subspace of a tuple of vector-valued Taylor
samples by one interpolation matrix. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace PolynomialVectors
noncomputable section
open Classical Finset Module Polynomial JetRecurrence JetTranslation ArrayActions

variable {K V B C : Type} [Field K] {m b n l : ℕ}
variable [Fintype V] [Fintype C]
def atWord (u : K) (k : ℕ) (w : V → K[X]) := fun v => (taylor u (w v)).coeff k
def read (m b : ℕ) (t : K) (w : V → K[X]) : Index m b → (V → K) :=
  fun i => atWord ((node i.1:K)+t) i.2 w

omit [Fintype V] in
lemma apply_matrix (hf : (factor m b:K) ≠ 0) (w : V → K[X])
    (hw : ∀ v, (w v).natDegree < m*b) (t : ℤ) :
    lift K (V → K) (matrix m b t) (read m b 0 w) =
      (factor m b:K) • read m b (t:K) w := by
  funext i v
  rw [lift_eval,Finset.sum_apply]
  have hi := congrFun (act hf t ⟨w v,small (hw v)⟩) i
  exact hi

omit [Fintype V] in
lemma product (P : K[X]) (w : V → K[X]) (t : K) (k : ℕ) :
    atWord t k (fun i => P * w i) =
      ∑ j ∈ range (k+1), (taylor t P).coeff j • atWord t (k-j) w := by
  funext i
  simp only [atWord,taylor_mul,coeff_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun j u =>
      (taylor t P).coeff j * (taylor t (w i)).coeff u)]

omit [Fintype V] in
lemma product_inside (P : K[X]) {w : V → K[X]} {t : K} (k : ℕ)
    {U : Submodule K (V → K)} (hw : ∀ j ≤ k, atWord t j w ∈ U) :
    atWord t k (fun i => P * w i) ∈ U := by
  rw [product]
  exact U.sum_mem fun j _ => U.smul_mem _ (hw _ (Nat.sub_le _ _))

def piece (u : Index n b) (w : V → K[X]) := fun i => (packets K u).val * w i

omit [Fintype V] in
lemma inside {w : V → K[X]} {z : K} {U : Submodule K (V → K)}
    (u : Index n b) (k : Fin b) (hw : ∀ h < b, atWord z h w ∈ U) :
    atWord z k (piece u w) ∈ U :=
  product_inside _ _ (fun _ hh => hw _ (hh.trans_lt k.isLt))

omit [Fintype V] in
lemma small_piece {w : V → K[X]} (hw : ∀ i, (w i).natDegree ≤ l)
    (hs : n*b + l ≤ m*b) (u : Index n b) (i : V) :
    (piece u w i).natDegree < m*b := by
  have hP : (packets K u).val.natDegree < n*b :=
    lt_of_le_of_lt natDegree_map_le (modest u).deg
  exact lt_of_le_of_lt natDegree_mul_le ((Nat.add_lt_add_of_lt_of_le hP (hw i)).trans_le hs)

omit [Fintype V] in
lemma principal (u : Index n b) (i : Fin n) (k : Fin b) (w : V → K[X])
    (hk : k ≤ u.2) :
    atWord (node i:K) k (piece u w) =
      if (i,k) = u then (factor n b:K) • atWord (node i:K) 0 w else 0 := by
  have hc (j : Fin b) : (taylor (node i:K) (packets K u).val).coeff j =
      if (i,j) = u then (factor n b:K) else 0 := by
    have h := at_zero (K:=K) u (i,j)
    change (taylor ((node i:K)+0) (packets K u).val).coeff j = _ at h
    rwa [add_zero] at h
  unfold piece
  rw [product,sum_eq_single_of_mem k.val (by simp)]
  · rw [hc k,Nat.sub_self]
    split <;> simp
  intro j hj hne
  have hl : j < k.val := by rw [mem_range] at hj; omega
  let d : Fin b := ⟨j,hl.trans k.isLt⟩
  have hn : (i,d) ≠ u := by
    intro e
    have he : d = u.2 := congrArg Prod.snd e
    exact (not_lt_of_ge hk) (he ▸ (show d < k from hl))
  rw [show j = d.val from rfl,hc d,ite_eq_right hn,zero_smul]

omit [Fintype V] in
lemma triangular {a : K} (ha : a ≠ 0)
    {X : Index n b × C → Index m b → (V → K)}
    (at_node : Index n b → Index m b)
    {Y : Index n b → C → V → K} (hy : ∀ u, LinearIndependent K (Y u))
    (hx : ∀ (u v : Index n b) (c : C), u.2 ≤ v.2 →
      X (v,c) (at_node u) = if u = v then a • Y u c else 0) :
    LinearIndependent K X := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hz : ∀ j, ∀ u : Index n b, u.2.val = j → ∀ c, g (u,c) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro u hu
      have he := congrFun hg (at_node u)
      rw [Finset.sum_apply,Fintype.sum_prod_type,sum_eq_single_of_mem u (mem_univ _)] at he
      · have ht : ∑ c, (g (u,c) * a) • Y u c = 0 := by
          simpa only [Pi.smul_apply,hx u u _ le_rfl,ite_true,← mul_smul,Pi.zero_apply] using he
        intro c
        exact (mul_eq_zero.mp ((Fintype.linearIndependent_iff.mp (hy u)) _ ht c)).resolve_right ha
      intro v _ hv
      apply sum_eq_zero
      intro c _
      by_cases h : u.2 ≤ v.2
      · rw [Pi.smul_apply,hx u v c h,ite_eq_right (Ne.symm hv),smul_zero]
      have hj : v.2.val < j := hu ▸ (show v.2.val < u.2.val from lt_of_not_ge h)
      rw [ih _ hj v rfl c,zero_smul,Pi.zero_apply]
  exact fun i => hz _ i.1 rfl i.2

omit [Fintype V] in
lemma independent (hn : n ≤ m) (hf : (factor n b:K) ≠ 0)
    (w : Fin n → C → V → K[X])
    (hi : ∀ i, LinearIndependent K (fun c => atWord (node i:K) 0 (w i c))) :
    LinearIndependent K (fun z : Index n b × C =>
      read m b (0:K) (piece z.1 (w z.1.1 z.2))) := by
  refine triangular hf (fun u => (u.1.castLE hn,u.2))
    (Y:=fun u c => atWord (node u.1:K) 0 (w u.1 c)) (fun u => hi _) ?_
  intro u v c h
  change atWord ((node (u.1.castLE hn):K)+0) u.2 (piece v (w v.1 c)) = _
  rw [add_zero,show node (u.1.castLE hn) = node u.1 from rfl,principal v _ _ _ h]
  change (if u = v then _ else _) = _
  split
  · rename_i e; subst v; rfl
  rfl

variable [Fintype B]
omit [Fintype V] in
theorem apply_nodes (t : ℤ) (hn : n ≤ m) (hs : n*b+l ≤ m*b)
    (hf : (factor n b:K) ≠ 0) (hg : (factor m b:K) ≠ 0)
    (s u : Index m b → (B → K) →ₗ[K] (V → K))
    (p : (V → K) →ₗ[K] (B → K)) (hl : ∀ j, Function.LeftInverse p (s j))
    (hr : ∀ i, Function.LeftInverse p (u i))
    (w : Fin n → C → V → K[X])
    (hw : ∀ i c z, (w i c z).natDegree ≤ l)
    (hi : ∀ i, LinearIndependent K (fun c => atWord (node i:K) 0 (w i c)))
    (hx : ∀ i c (j : Index m b), ∀ k < b,
      atWord (node j.1:K) k (w i c) ∈ LinearMap.range (s j))
    (hy : ∀ i c (j : Index m b), ∀ k < b,
      atWord ((node j.1:K)+t) k (w i c) ∈ LinearMap.range (u j)) :
    cost (matrix m b t) s u + n*b*Fintype.card C ≤ m*b*Fintype.card B := by
  have hx' (z : Index n b × C) (j : Index m b) :
      read m b (0:K) (piece z.1 (w z.1.1 z.2)) j ∈ LinearMap.range (s j) := by
    unfold read
    rw [add_zero]
    exact inside _ _ (hx _ _ _)
  have hy' (z : Index n b × C) (j : Index m b) :
      lift K (V → K) (matrix m b t) (read m b 0 (piece z.1 (w z.1.1 z.2))) j ∈
        LinearMap.range (u j) := by
    rw [apply_matrix hg _ (small_piece (hw _ _) hs _),Pi.smul_apply]
    exact (LinearMap.range (u j)).smul_mem _ (inside _ _ (hy _ _ _))
  simpa [Index] using image_bound p hl hr (independent hn hf w hi) hx' hy'

end
end PolynomialVectors
