import PatternProbes

/- Signed integer digits. One extra coordinate records the variable base. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace IntegerDigits
noncomputable section
open Classical Finset MvPolynomial IntegralExpressions PatternProbes PivotChart

variable {α ι β I : Type} {a A L B : ℕ}

lemma expand_nat (hb : 0 < B) (n : ℕ) (h : n < B^L) :
    ∃ f : Fin L → ℤ, (∀ j, |f j| ≤ B) ∧ (∑ j, f j * (B:ℤ)^j.val) = n := by
  induction L generalizing n with
  | zero =>
    simp only [pow_zero] at h
    exact ⟨0,by simp,by simp [show n = 0 by omega]⟩
  | succ L ih =>
    obtain ⟨f,hf,he⟩ := ih (n/B) ((Nat.div_lt_iff_lt_mul hb).mpr (by rwa [← pow_succ]))
    refine ⟨Fin.cons ((n%B:ℕ):ℤ) f,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero =>
        rw [Fin.cons_zero,abs_of_nonneg (Int.natCast_nonneg _)]
        exact Int.ofNat_le.mpr (Nat.mod_lt n hb).le
      | succ i => simpa using hf i
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.val_zero,pow_zero,mul_one,Fin.cons_succ,Fin.val_succ,pow_succ,
      ← mul_assoc,← sum_mul,he]
    exact_mod_cast (by rw [mul_comm, Nat.mod_add_div] : n%B + n/B*B = n)

lemma expand (hb : 0 < B) (z : ℤ) (h : |z| < (B:ℤ)^L) :
    ∃ f : Fin L → ℤ, (∀ j, |f j| ≤ B) ∧ (∑ j, f j * (B:ℤ)^j.val) = z := by
  obtain ⟨f,hf,he⟩ := expand_nat (L := L) hb z.natAbs (by rw [← Int.natCast_natAbs] at h; exact_mod_cast h)
  rw [Int.natCast_natAbs] at he
  by_cases hz : 0 ≤ z
  · exact ⟨f,hf,he.trans (abs_of_nonneg hz)⟩
  refine ⟨-f,fun j => by simpa using hf j,?_⟩
  simp [neg_mul,sum_neg_distrib,he,abs_of_neg (lt_of_not_ge hz)]

def assemble (z : α) (d : Fin L → α) : ZPoly α :=
  ∑ i, X (d i) * X z ^ i.val

lemma degree (z : α) (d : Fin L → α) : (assemble z d).totalDegree ≤ L := by
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_mul ..).trans ?_
  apply (Nat.add_le_add le_rfl (totalDegree_pow ..)).trans
  rw [totalDegree_X,totalDegree_X,mul_one]
  omega

lemma read (x : α → ℤ) (z : α) (d : Fin L → α) :
    eval x (assemble z d) = ∑ i, x (d i) * x z ^ i.val := by
  simp only [assemble,map_sum,map_mul,map_pow,eval_X]

variable {R Q : β → Type} [∀ j, Fintype (Q j)] {c : ∀ j, Chart ι (R j) (Q j)}

abbrev Extra (R Q : β → Type) := Σ j, Option (Q j ⊕ R j)
abbrev Alphabet (ι : Type) (R Q : β → Type) (a A : ℕ) :=
  Option ((ι × Fin a) ⊕ (Extra R Q × Fin A))

def primary (i : ι) (k : Fin a) : Alphabet ι R Q a A := some (.inl (i,k))
def extra (i : Extra R Q) (k : Fin A) : Alphabet ι R Q a A := some (.inr (i,k))

def code (c : ∀ j, Chart ι (R j) (Q j)) (a A : ℕ) : Code (Alphabet ι R Q a A) c where
  V i := assemble none (primary i)
  U j k := assemble none (extra ⟨j,some (.inl k)⟩)
  G j := assemble none (extra ⟨j,none⟩)
  Y j k := assemble none (extra ⟨j,some (.inr k)⟩)

omit [∀ j, Fintype (Q j)] in
lemma valid (ha : a ≤ A) : ValidCode (code c a A) a A :=
  ⟨ha,fun _ => degree ..,fun _ _ => degree ..,fun _ => degree ..,fun _ _ => degree ..⟩

def bundle (g : β → ℤ) (u : ∀ j, Q j → ℤ) (y : ∀ j, R j → ℤ) : Extra R Q → ℤ :=
  fun i => i.2.elim (g i.1) (Sum.elim (u i.1) (y i.1))

theorem encode (hb : 0 < B) (v : ι → ℤ) (g : β → ℤ) (u : ∀ j, Q j → ℤ)
    (y : ∀ j, R j → ℤ) (hf : ∀ j, fill (c j) v (u j) (g j) (y j) = v)
    (hv : ∀ i, |v i| < (B:ℤ)^a)
    (hg : ∀ j, |g j| < (B:ℤ)^A) (hu : ∀ j k, |u j k| < (B:ℤ)^A)
    (hy : ∀ j k, |y j k| < (B:ℤ)^A) :
    ∃ x : Alphabet ι R Q a A → ℤ, (∀ i, |x i| ≤ B) ∧
      ExactAt (code c a A) x ∧ values (code c a A).V x = v ∧
      ∀ j, eval x ((code c a A).G j) = g j := by
  have h : ∀ i, |bundle g u y i| < (B:ℤ)^A := by
    rintro ⟨j,_|(k|k)⟩
    · exact hg j
    · exact hu j k
    · exact hy j k
  choose l hl hl' using fun i => expand hb _ (hv i)
  choose r hr hr' using fun i => expand hb _ (h i)
  let x : Alphabet ι R Q a A → ℤ := fun i =>
    i.elim (B:ℤ) (Sum.elim (Function.uncurry l) (Function.uncurry r))
  have he (i) : eval x (assemble none (extra i)) = bundle g u y i :=
    (read ..).trans (hr' i)
  have h1 : values (code c a A).V x = v := funext fun i => (read x none (primary i)).trans (hl' i)
  have h2 (j) : values ((code c a A).U j) x = u j := funext fun k => he ⟨j,some (.inl k)⟩
  have h3 (j) : eval x ((code c a A).G j) = g j := he ⟨j,none⟩
  have h4 (j) : values ((code c a A).Y j) x = y j := funext fun k => he ⟨j,some (.inr k)⟩
  refine ⟨x,?_,?_,h1,h3⟩
  · rintro (_|(⟨i,k⟩|⟨i,k⟩))
    · exact (abs_of_nonneg (Int.natCast_nonneg B)).le
    · exact hl i k
    · exact hr i k
  intro j
  rw [Fits,h1,h2,h3,h4]
  exact hf j

end
end IntegerDigits
