import PivotSolve

/- Removing the pivot restrictions and specializing the resulting universal identity. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace UniversalResidues
noncomputable section
open Classical Finset MvPolynomial
open WittTools WittGrading PivotChart PivotSolve PivotEnergy SlotCounts

variable {ι H Q A B K E α : Type} {p n s b : ℕ} [Field K] [CommRing A] [CommRing B]

abbrev Params (ι Q : Type) := ι ⊕ Option Q
abbrev RingOf (ι Q : Type) (s : ℕ) (K : Type) [Field K] :=
  Scalar (Params ι Q) s K

def col (p s : ℕ) (K : Type) [Field K] (i : ι) :
    WP p (s+1) (Slot (Params ι Q) s) K := WittGrading.vars p (s+1) K (.inl i)

def extra (p s : ℕ) (K : Type) [Field K] (j : Option Q) :
    WP p (s+1) (Slot (Params ι Q) s) K := WittGrading.vars p (s+1) K (.inr j)

def mark : Slot (Params ι Q) s := (.inr none,0)
def ind (i : ι) : Slot (Params ι Q) s := (.inl i,0)
def symbol (Q : Type) (s : ℕ) (K : Type) [Field K] (i : ι) : RingOf ι Q s K := X (ind i)

variable (c : Chart ι H Q) [Fintype Q] [Fact p.Prime]
def whole (p s : ℕ) (K : Type) [Field K] [Fact p.Prime] :
    ι → WP p (s+1) (Slot (Params ι Q) s) K :=
  fill c (col p s K) (extra p s K ∘ some) (extra p s K none) (col p s K ∘ c.row)

omit [Fintype Q] in
lemma changing (g : ι → WP p n α K) (u : Poly α K →+* A) (f : Poly (ι × Fin n) K) :
    u (subst g f) =
      eval₂Hom (u.comp C) (fun j : ι × Fin n => (change p n u (g j.1)).coeff j.2) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [subst,aeval_C,algebraMap_eq,eval₂Hom_C]; rfl
  | add f h hf hh => rw [map_add,map_add,hf,hh,map_add]
  | mul_X f j hf =>
    rcases j with ⟨i,j⟩
    rw [map_mul,subst_X,map_mul,hf,map_mul,eval₂Hom_X']
    rfl

variable [Field E]

omit [Fact p.Prime] in
lemma independent (u : RingOf ι Q s K →+* E) (hu : Function.Injective u) :
    (minor c (u ∘ symbol Q s K)).det ≠ 0 ∧ (aug c (u ∘ symbol Q s K)).det ≠ 0 := by
  let e : Slot (Params ι Q) s → K := fun i => i.1.elim (specialize c K) (fun _ => 0)
  apply generic c (symbol Q s K) u hu (eval e)
  funext i
  exact eval_X _

variable [CharP E p]

def transported (p : ℕ) [Fact p.Prime] (u : RingOf ι Q s K →+* E) (i : ι) :=
  change p (s+1) u (col p s K i)

omit [Fintype Q] [CharP E p] in
lemma move_col (u : RingOf ι Q s K →+* E) (i : ι) :
    change p (s+1) (VariableOrder.move u mark) (col p s K i) =
      change p (s+1) Polynomial.C (transported p u i) := by
  apply TruncatedWittVector.ext
  intro j
  unfold col transported
  simp [col,change_apply,WittGrading.coeff_vars,VariableOrder.move_X,mark]

omit [Fintype Q] [CharP E p] in
lemma move_extra (u : RingOf ι Q s K →+* E) :
    Polynomial.X ∣ (change p (s+1) (VariableOrder.move u mark) (extra p s K none)).coeff 0 := by
  rw [change_apply,extra,WittGrading.coeff_vars,VariableOrder.move_X]
  simp [mark]

lemma lifted (u : RingOf ι Q s K →+* E) (hu : Function.Injective u) :
    ∃ w : ι → W p (s+1) (Polynomial E), Polynomial.X ∣ (w (key c)).coeff 0 ∧
      simplify c w =
        change p (s+1) (VariableOrder.move u mark) ∘ whole c p s K := by
  let v := transported p u
  have hv : base p s E ∘ v = u ∘ symbol Q s K := rfl
  have he := independent c u hu
  rw [← hv] at he
  obtain ⟨z,hz,hd⟩ := solve c he.1 he.2
  let T := change p (s+1) (Polynomial.C : E →+* Polynomial E)
  let F := change p (s+1) (VariableOrder.move u mark)
  let h := F (extra p s K none)
  have hV : F ∘ col p s K = T ∘ v := funext (move_col u)
  have hz' (j) : linear c (T ∘ v) (T ∘ z) (c.pivot (some j)) = (T ∘ v) (label c j) := by
    rw [← map_linear,hz]
    rfl
  have hd' := hd.map T
  rw [map_sub,map_linear] at hd'
  obtain ⟨w,hw,hw'⟩ := restore c (T ∘ v)
    (F ∘ (extra p s K ∘ some)) h (T ∘ z) hz' hd'
  refine ⟨w,?_,?_⟩
  · exact (move_extra u).trans (map_dvd (base p s (Polynomial E)) hw)
  change simplify c w = F ∘ whole c p s K
  rw [whole,map_fill,hV,← Function.comp_assoc F (col p s K) c.row,hV]
  exact hw'

lemma send (φ : K →+* A) (w : ι → W p (s+1) A)
    {f : Scalar ι s K}
    (h : X (key c,(0 : Fin (s+1))) ^ b ∣ subst (transform c p s K) f) :
    (w (key c)).coeff 0 ^ b ∣
      eval₂Hom φ (fun j : Slot ι s => (simplify c w j.1).coeff j.2) f := by
  let L : Scalar ι s K →+* A := eval₂Hom φ (fun j => (w j.1).coeff j.2)
  have hw : change p (s+1) L ∘ WittGrading.vars p (s+1) K = w := by
    funext i
    apply TruncatedWittVector.ext
    intro j
    rw [Function.comp_apply,change_apply,WittGrading.coeff_vars]
    exact eval₂Hom_X' _ _ _
  have hφ : L.comp C = φ := RingHom.ext fun t => eval₂Hom_C .. 
  have hx : L (X (key c,(0:Fin (s+1)))) = (w (key c)).coeff 0 := eval₂Hom_X' _ _ _
  have he := map_dvd L h
  rw [map_pow,hx,changing,hφ] at he
  have ht : change p (s+1) L ∘ transform c p s K = simplify c w := by
    rw [transform,map_simplify,hw]
  have hh : (w (key c)).coeff 0 ^ b ∣
    eval₂Hom φ (fun j : Slot ι s => ((change p (s+1) L ∘ transform c p s K) j.1).coeff j.2)
      f := he
  rwa [ht] at hh

lemma all_residues [CharP K p] {f : Scalar ι s K}
    (h : X (key c,(0 : Fin (s+1))) ^ b ∣ subst (transform c p s K) f) :
    X mark ^ b ∣ subst (whole c p s K) f := by
  let R := RingOf ι Q s K
  let E := FractionRing R
  let u := algebraMap R E
  have hu := IsFractionRing.injective R E
  apply VariableOrder.test u hu
  let _ : CharP E p := IsFractionRing.charP R p
  obtain ⟨w,hw,he⟩ := lifted (p := p) c u hu
  let L := VariableOrder.move u mark
  have hs := send c (L.comp C) w h
  rw [he] at hs
  rw [changing]
  exact (pow_dvd_pow_of_dvd hw b).trans hs

def Uniform (p b : ℕ) [Fact p.Prime] (f : Scalar ι s K) : Prop :=
  ∀ (α : Type) (v : ι → WP p (s+1) α K) (u : Q → WP p (s+1) α K)
    (g : WP p (s+1) α K) (y : H → WP p (s+1) α K),
      g.coeff 0 ^ b ∣ subst (fill c v u g y) f

lemma specialize_full {f : Scalar ι s K} (h : X mark ^ b ∣ subst (whole c p s K) f) :
    Uniform c p b f := by
  intro α v u g y
  let w : Params ι Q → WP p (s+1) α K := Sum.elim (edit c v y) (fun j => j.elim g u)
  let L := change p (s+1) (subst w).toRingHom
  have hw (i) : L (col p s K i) = edit c v y i := change_vars w (.inl i)
  have hu (j) : L (extra p s K (some j)) = u j := change_vars w (.inr (some j))
  have hg : L (extra p s K none) = g := change_vars w (.inr none)
  have hV : L ∘ col p s K = edit c v y := funext hw
  have hU : L ∘ (extra p s K ∘ some) = u := funext hu
  have ht : L ∘ whole c p s K = fill c v u g y := by
    rw [whole,map_fill,hV,hU,hg,← Function.comp_assoc L (col p s K) c.row,
      hV,edit,Function.extend_comp c.row.injective]
    funext k
    by_cases h : k ∈ Set.range c.row
    · obtain ⟨i,rfl⟩ := h
      change fill c (edit c v y) u g y (c.row i) = _
      simp only [fill,inside,linear,stable]
    change fill c (edit c v y) u g y k = _
    rw [fill,fill,untouched _ _ _ h,untouched _ _ _ h,untouched _ _ _ h]
  have hh := map_dvd (subst w) h
  rw [map_pow,mark,subst_X,subst_subst] at hh
  change g.coeff 0 ^ b ∣ subst (L ∘ whole c p s K) f at hh
  rwa [ht] at hh

theorem uniform_auxiliary {J : Type} [Fintype J] [Fintype ι] [Nonempty ι]
    {Rows Slopes : J → Type} [∀ j, Fintype (Rows j)] [∀ j, Fintype (Slopes j)]
    (charts : ∀ j, Chart ι (Rows j) (Slopes j))
    (hk : ∀ j, 8*b+16+(Fintype.card (Slopes j)+1) ≤ Fintype.card (Rows j)) :
    ∃ s T : ℕ, 0 < s ∧ s+1 ≤ T ∧ ∀ (p : ℕ) [Fact p.Prime]
      (K : Type) [Field K] [CharP K p] [Infinite K],
      ∃ f : Scalar ι s K, f ≠ 0 ∧ SignedWeights.Bound (deg p)
        ((3 * Fintype.card ι * (T*p^s):ℕ):ℤ) f ∧
          ∀ j, Uniform (charts j) p (b*(T*p^s)) f := by
  obtain ⟨s,T,hs,hT,h⟩ := MonomialGrid.data ι (Fintype.card J)
  refine ⟨s,T,hs,hT,?_⟩
  intro p hp K _ _ _
  obtain ⟨U,V,L,hv⟩ := h p hp.out.pos
  obtain ⟨f,hf,hd,hg⟩ := find_one (fun j => transform (charts j) p s K)
    (fun j => key (charts j)) (fun j => free (charts j))
    (fun j => feasible (charts j) (hk j)) hv
  exact ⟨f,hf,hd,fun j => specialize_full _ (all_residues _ (hg j))⟩
end
end UniversalResidues
