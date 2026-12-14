import ArrayCosts
import SmoothSections

/- The height and rank estimates travel together. The matrices
in a route work for every eligible packet and every common left
translate, including the translate used on a return journey. -/
set_option autoImplicit false
set_option maxHeartbeats 890000
namespace SectionRoutes
noncomputable section
open Classical Finset SubsetShift ArrayActions ArrayCosts SmoothSections IntegralArrays

structure Budget where
  q : ℕ
  c : ℕ
  C : ℕ
  qpos : 0 < q
  cpos : 0 < c

variable {ι I J K B V : Type} [DecidableEq ι] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Field K] [Fintype B]
  {P : Budget} {x y u : I → G ι ℤ} {a a' l l' : ℕ}

def pre (F : G ι ℤ → (B → K) →ₗ[K] (V → K)) (g : G ι ℤ) (x : I → G ι ℤ) :=
  fun i => F (g * x i)

def Serves (P : Budget) (x y : I → G ι ℤ) (l : ℕ) (A : Matrix I I ℤ) : Prop :=
  ∀ {K B V : Type} [Field K] [Fintype B] (F : G ι ℤ → (B → K) →ₗ[K] (V → K)),
    Smooth P.q P.c P.C F → ∀ g : G ι ℤ,
    cost A (pre F g x) (pre F g y) * P.q ≤ l * (Fintype.card I * Fintype.card B)

def Route (P : Budget) (x y : I → G ι ℤ) (a l : ℕ) : Prop :=
  ∃ A : Matrix I I ℤ, Good a A ∧ Serves P x y l A

def Both (P : Budget) (x y : I → G ι ℤ) (a l : ℕ) : Prop :=
  Route P x y a l ∧ Route P y x a l

lemma widen (h : Route P x y a l) (h1 : a ≤ a') (h2 : l ≤ l') : Route P x y a' l' := by
  obtain ⟨A,hA,he⟩ := h
  exact ⟨A,up hA h1, fun F hF g => (he F hF g).trans (Nat.mul_le_mul_right _ h2)⟩

lemma concatenate (h : Route P x y a l) (h' : Route P y u a' l') :
    Route P x u (a+a') (l+l') := by
  obtain ⟨A,hA,he⟩ := h
  obtain ⟨D,hD,hd⟩ := h'
  refine ⟨D*A,by rw [add_comm]; exact join hD hA,?_⟩
  intro K B V _ _ F hF g
  refine (Nat.mul_le_mul_right P.q (chain D A _ (pre F g y) _)).trans ?_
  rw [add_mul,add_mul]
  exact Nat.add_le_add (he F hF g) (hd F hF g)

lemma reindex (h : Route P x y a l) (e : J ≃ I) :
    Route P (x ∘ e) (y ∘ e) a l := by
  obtain ⟨A,hA,he⟩ := h
  refine ⟨A.submatrix e e,labels hA e,?_⟩
  intro K B V _ _ F hF g
  rw [Fintype.card_congr e]
  exact (Nat.mul_le_mul_right P.q (relabel_cost e A (pre F g x) (pre F g y))).trans (he F hF g)

lemma translate (h : Route P x y a l) (t : G ι ℤ) :
    Route P (fun i => t * x i) (fun i => t * y i) a l := by
  obtain ⟨A,hA,he⟩ := h
  refine ⟨A,hA,?_⟩
  intro K B V _ _ F hF g
  have ha (w : I → G ι ℤ) : pre F g (fun i => t * w i) = pre F (g*t) w := by
    funext i
    simp only [pre,mul_assoc]
  rw [ha,ha]
  exact he F hF (g*t)

lemma direct_sum {s t : I × J → G ι ℤ} (h : ∀ j,
    Route P (fun i => s (i,j)) (fun i => t (i,j)) a l) :
    Route P s t a l := by
  choose A hA he using h
  refine ⟨Matrix.blockDiagonal A,blocks A hA,?_⟩
  intro K B V _ _ F hF g
  refine (Nat.mul_le_mul_right P.q (block_sum A _ _)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (fun j _ => he j F hF g)).trans_eq ?_
  rw [sum_const,card_univ,smul_eq_mul,Fintype.card_prod]
  ring

lemma swap (σ : Equiv.Perm I) (D : Finset I) (h : D.card * P.q ≤ l * Fintype.card I)
    (he : ∀ i, i ∉ D → x (σ i) = y i) : Route P x y 0 l := by
  refine ⟨perm σ,reorder σ,?_⟩
  intro K B V _ _ F _ g
  refine (Nat.mul_le_mul_right P.q (perm_cost σ _ _ D ?_)).trans ?_
  · intro i hi
    simp only [pre,he i hi]
  rw [Module.finrank_fintype_fun_eq_card,mul_right_comm,← mul_assoc l]
  exact Nat.mul_le_mul_right _ h

lemma pairing (σ : Equiv.Perm I) (D : Finset I) (h : D.card * P.q ≤ l * Fintype.card I)
    (he : ∀ i, i ∉ D → x (σ i) = y i) : Both P x y 0 l := by
  refine ⟨swap σ D h he,swap σ.symm (D.map σ.toEmbedding) (by rw [card_map]; exact h) ?_⟩
  intro i hi
  simpa only [Equiv.apply_symm_apply] using (he _ (mt mem_map_equiv.mpr hi)).symm

lemma identity (P : Budget) (x : I → G ι ℤ) : Both P x x 0 0 :=
  pairing (Equiv.refl _) ∅ (by simp) (fun _ _ => rfl)

lemma glue (h : Both P x y a l) (h' : Both P y u a' l') :
    Both P x u (a+a') (l+l') :=
  ⟨concatenate h.1 h'.1,by rw [add_comm a,add_comm l]; exact concatenate h'.2 h.2⟩

lemma relabel (h : Both P x y a l) (e : J ≃ I) :
    Both P (x ∘ e) (y ∘ e) a l :=
  ⟨reindex h.1 e,reindex h.2 e⟩

lemma stack {s t : I × J → G ι ℤ} (h : ∀ j,
    Both P (fun i => s (i,j)) (fun i => t (i,j)) a l) :
    Both P s t a l :=
  ⟨direct_sum (fun j => (h j).1),direct_sum (fun j => (h j).2)⟩

lemma repeat_left (h : Both P x y a l) (J : Type) [Fintype J] [DecidableEq J] :
    Both P (fun i : I × J => x i.1) (fun i => y i.1) a l := stack (fun _ => h)

lemma iterate {n : ℕ} (s : ℕ → I → G ι ℤ) (h : ∀ j < n, Both P (s j) (s (j+1)) a l) :
    Both P (s 0) (s n) (n*a) (n*l) := by
  induction n with
  | zero => simpa using identity P (s 0)
  | succ n ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact glue (ih (fun j hj => h _ (Nat.lt_succ_of_lt hj))) (h n (Nat.lt_succ_self _))

end
end SectionRoutes
