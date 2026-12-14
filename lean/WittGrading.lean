import SlotScaling
import WittTools

/- A single signed weight calculation covers degrees, orders of vanishing
and energy under Witt operations. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace WittGrading
noncomputable section
open Classical Finset MvPolynomial SignedWeights SlotScaling WittTools

variable {p n : ℕ} [Fact p.Prime]
variable {ι α β K : Type} [Field K] [CharP K p] [Infinite K]
variable {w : α → ℤ} {a b c : ℤ}

abbrev Poly (ι K : Type) [Field K] := MvPolynomial ι K
abbrev WP (p n : ℕ) (α K : Type) [Field K] := W p n (Poly α K)
variable {x y : WP p n α K}

def Gr (w : α → ℤ) (a b : ℤ) (x : WP p n α K) :=
  ∀ j : Fin n, Bound w ((a + b * j.val) * (p:ℤ)^j.val) (x.coeff j)

def wt (p : ℕ) (r : ι × Fin n) := p ^ r.2.val

def vars (p n : ℕ) (K : Type) [Field K] (i : ι) : WP p n (ι × Fin n) K :=
  TruncatedWittVector.mk p (fun j => X (i,j))

omit [Fact p.Prime] [CharP K p] [Infinite K] in
lemma coeff_vars (i : ι) (j : Fin n) : (vars p n K i).coeff j = X (i,j) := rfl

omit [Infinite K] in
lemma scale_vars (i : ι) (t : K) :
    change p n (dilate (wt p) t) (vars p n K i) = digit p n 0 (C t) * vars p n K i := by
  ext j
  rw [change_apply,scale,coeff_vars,dilate_X,map_pow]
  rfl

def op {A : Type} [CommRing A] (b : Bool) (u v : A) := if b then u-v else u+v

omit [Infinite K] in
lemma homogeneity (r : Bool) (j : Fin n) (t : K) :
    dilate (wt p) t ((op r (vars p n K false) (vars p n K true)).coeff j) =
      C (t^(p^j.val)) * (op r (vars p n K false) (vars p n K true)).coeff j := by
  rw [← change_apply,map_pow,← scale]
  unfold op
  split
  · rw [map_sub,scale_vars,scale_vars,mul_sub]
  rw [map_add,scale_vars,scale_vars,mul_add]

def pairs (x y : WP p n α K) (r : Bool × Fin n) : Poly α K :=
  if r.1 then y.coeff r.2 else x.coeff r.2

omit [CharP K p] [Infinite K] in
lemma op_eval (x y : WP p n α K) (r : Bool) (j : Fin n) :
    aeval (pairs x y) ((op r (vars p n K false) (vars p n K true)).coeff j) =
      (op r x y).coeff j := by
  let T := (aeval (R := K) (pairs x y)).toRingHom
  have hx : change p n T (vars p n K false) = x := by
    apply TruncatedWittVector.ext
    intro k
    rw [change_apply,coeff_vars]
    exact aeval_X (R := K) (pairs x y) (false,k)
  have hy : change p n T (vars p n K true) = y := by
    apply TruncatedWittVector.ext
    intro k
    rw [change_apply,coeff_vars]
    exact aeval_X (R := K) (pairs x y) (true,k)
  change T _ = _
  rw [← change_apply]
  unfold op
  split <;> simp only [map_add,map_sub,hx,hy]

lemma Gr.combine (hx : Gr w a b x) (hy : Gr w a b y) (hb : 0 ≤ b) (r : Bool) :
    Gr w a b (op r x y) := by
  let v : Bool × Fin n → ℤ := fun k => (a + b*k.2.val)*(p:ℤ)^k.2.val
  intro j
  have hc : ∀ k : Bool × Fin n, wt p k ≤ p^j.val →
      v k ≤ (a + b * j.val) * (wt p k:ℤ) := by
    intro k hk
    have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
    have hle : k.2.val ≤ j.val := (Nat.pow_le_pow_iff_right hp).mp hk
    unfold v wt
    rw [Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) hb)) (by positivity)
  rw [← op_eval]
  have h := dilated_bound (homogeneity (K := K) r j) hc
  rw [Nat.cast_pow] at h
  apply h.substitute
  intro k
  unfold pairs
  split
  · exact hy _
  · exact hx _

lemma Gr.add (hx : Gr w a b x) (hy : Gr w a b y) (hb : 0 ≤ b) :
    Gr w a b (x+y) := hx.combine hy hb false

lemma Gr.sub (hx : Gr w a b x) (hy : Gr w a b y) (hb : 0 ≤ b) :
    Gr w a b (x-y) := hx.combine hy hb true

omit [CharP K p] [Infinite K] in
lemma Gr.zero (p n : ℕ) [Fact p.Prime] (w : α → ℤ) (a b : ℤ) :
    Gr w a b (0 : WP p n α K) := by
  intro j
  rw [TruncatedWittVector.coeff_zero]
  exact Bound.zero _ _

lemma Gr.neg (hx : Gr w a b x) (hb : 0 ≤ b) : Gr w a b (-x) := by
  simpa using (Gr.zero p n w a b).sub hx hb

lemma Gr.sum {s : Finset β} {f : β → WP p n α K}
    (hf : ∀ i ∈ s, Gr w a b (f i)) (hb : 0 ≤ b) :
    Gr w a b (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Gr.zero p n w a b 
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hf i (mem_insert_self ..)).add (ih fun j hj => hf _ (mem_insert_of_mem hj)) hb

lemma Gr.mul (hx : Gr w a b x) (hy : Gr w c b y) (hb : 0 ≤ b) :
    Gr w (a+c) b (x*y) := by
  rw [representation x,representation y,sum_mul]
  refine Gr.sum ?_ hb
  intro i _
  rw [mul_sum]
  refine Gr.sum ?_ hb
  intro j _ k
  rw [digit_product,coeff_digit]
  split
  · rename_i he
    have h := ((hx i).pow (p^j.val)).mul ((hy j).pow (p^i.val))
    convert h using 1
    rw [he,Nat.cast_add,pow_add,Nat.cast_pow,Nat.cast_pow]
    ring
  exact Bound.zero _ _

omit [CharP K p] [Infinite K] in
lemma Gr.one (p n : ℕ) [Fact p.Prime] (w : α → ℤ) (b : ℤ) :
    Gr w 0 b (1 : WP p n α K) := by
  intro j
  rw [← WittTools.one,coeff_digit]
  split
  · rename_i he
    rw [he]
    simpa using Bound.one (R := K) w
  exact Bound.zero _ _

lemma Gr.pow (hx : Gr w a b x) (hb : 0 ≤ b) (m : ℕ) :
    Gr w (m*a) b (x^m) := by
  induction m with
  | zero => simpa using (Gr.one (K := K) p n w b)
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hx hb

omit [Fact p.Prime] [CharP K p] [Infinite K] in
lemma Gr.mono (hx : Gr w a b x) (h : a ≤ c) : Gr w c b x := fun j =>
  (hx j).mono (mul_le_mul_of_nonneg_right (add_le_add h le_rfl) (by positivity))

lemma Gr.prod {s : Finset β} {f : β → WP p n α K} {A : β → ℤ}
    (hf : ∀ i ∈ s, Gr w (A i) b (f i)) (hb : 0 ≤ b) :
    Gr w (∑ i ∈ s, A i) b (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty]; exact Gr.one p n w b
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (hf i (mem_insert_self ..)).mul (ih fun j hj => hf _ (mem_insert_of_mem hj)) hb

omit [CharP K p] [Infinite K] in
lemma Gr.int (w : α → ℤ) (hb : 0 ≤ b) (t : ℤ) :
    Gr w 0 b (t : WP p n α K) := by
  rw [← map_intCast (change p n (C : K →+* Poly α K))]
  intro j
  rw [change_apply]
  exact (Bound.const _ _).mono (by positivity)

omit [Fact p.Prime] [CharP K p] [Infinite K] in
lemma Gr.indet {u : ι → ℤ} (i : ι) :
    Gr (fun r : ι × Fin n => (u r.1 + b*r.2.val)*(p:ℤ)^r.2.val) (u i) b (vars p n K i) := by
  intro j
  rw [coeff_vars]
  exact Bound.var _ _

def place (w : ι → ℤ) (b : ℤ) (p : ℕ) (j : ι × Fin n) :=
  (w j.1 + b * j.2.val)*(p:ℤ)^j.2.val

def subst (g : ι → WP p n α K) :
    Poly (ι × Fin n) K →ₐ[K] Poly α K :=
  aeval (fun j => (g j.1).coeff j.2)

omit [Fact p.Prime] [CharP K p] [Infinite K] in
lemma substitute {m : ι → ℤ} {g : ι → WP p n α K} {f : Poly (ι × Fin n) K}
    (hf : Bound (place m b p) a f) (hg : ∀ i, Gr w (m i) b (g i)) :
    Bound w a (subst g f) :=
  hf.substitute (fun j => hg j.1 j.2)

omit [Fact p.Prime] [CharP K p] [Infinite K] in
lemma subst_X (g : ι → WP p n α K) (i : ι) (j : Fin n) :
    subst g (X (i,j)) = (g i).coeff j := aeval_X _ _

omit [Fact p.Prime] [CharP K p] [Infinite K] in
lemma subst_vars (f : Poly (ι × Fin n) K) :
    subst (vars p n K) f = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => rw [map_add,hf,hg]
  | mul_X f i hf => rw [map_mul,hf]; exact congrArg (f*·) (aeval_X _ i)

omit [CharP K p] [Infinite K] in
lemma change_vars (g : ι → WP p n α K) (i : ι) :
    change p n (subst g).toRingHom (vars p n K i) = g i := by
  apply TruncatedWittVector.ext
  intro j
  exact subst_X _ _ _

omit [CharP K p] [Infinite K] in
lemma subst_subst (g : ι → WP p n (β × Fin n) K) (h : β → WP p n α K)
    (f : Poly (ι × Fin n) K) :
    subst h (subst g f) = subst (fun i => change p n (subst h).toRingHom (g i)) f :=
  SignedWeights.compose _ _ f
end
end WittGrading
