import PairedVariables
import PivotEnergy

/- Base change and translations in Witt coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace WittEvaluation
noncomputable section
open Classical Finset MvPolynomial WittTools WittGrading PivotEnergy
open SlotCounts (Slot Expn)

abbrev Points (ι : Type) (p s : ℕ) (A : Type) [CommRing A] := ι → W p (s+1) A

variable {ι σ K A B : Type} {p s : ℕ} [Fact p.Prime] [Field K] [CommRing A] [CommRing B]

def run (φ : K →+* A) (z : Points ι p s A) : Scalar ι s K →+* A :=
  eval₂Hom φ (fun i => (z i.1).coeff i.2)

omit [Fact p.Prime] in
lemma run_C (φ : K →+* A) (z : Points ι p s A) (a : K) : run φ z (C a) = φ a :=
  eval₂Hom_C _ _ _

omit [Fact p.Prime] in
lemma run_X (φ : K →+* A) (z : Points ι p s A) (i : ι) (j : Fin (s+1)) :
    run φ z (X (i,j)) = (z i).coeff j :=
  by simp [run]

lemma run_nat (φ : K →+* A) (z : Points ι p s A) (ψ : A →+* B) (f : Scalar ι s K) :
    ψ (run φ z f) = run (ψ.comp φ) (fun i => change p (s+1) ψ (z i)) f :=
  map_eval₂Hom _ _ _ _

lemma run_vars (p : ℕ) [Fact p.Prime] (f : Scalar ι s K) :
    run C (vars p (s+1) K) f = f := subst_vars f

lemma run_ext {f g : Scalar ι s K} [Infinite K] (p : ℕ) [Fact p.Prime]
    (h : ∀ z : Points ι p s K, run (RingHom.id K) z f = run (RingHom.id K) z g) : f = g := by
  apply MvPolynomial.funext
  intro z
  exact h (fun i => TruncatedWittVector.mk p (fun j => z (i,j)))

lemma change_run (φ : K →+* A) (z : Points ι p s A) (i : ι) :
    change p (s+1) (run φ z) (vars p (s+1) K i) = z i := by
  apply TruncatedWittVector.ext
  exact fun j => run_X φ z i j

lemma change_comp {R : Type} [CommRing R] (φ : A →+* B) (ψ : R →+* A) (a : W p (s+1) R) :
    change p (s+1) φ (change p (s+1) ψ a) = change p (s+1) (φ.comp ψ) a := rfl

def shift (z : Points ι p s K) : Scalar ι s K →+* Scalar ι s K :=
  run C (fun i => vars p (s+1) K i + change p (s+1) C (z i))

lemma shift_C (z : Points ι p s K) (a : K) : shift z (C a) = C a := run_C _ _ _

lemma shift_run (φ : K →+* A) (z : Points ι p s K) (u : Points ι p s A)
    (f : Scalar ι s K) :
    run φ u (shift z f) = run φ (fun i => u i + change p (s+1) φ (z i)) f := by
  rw [shift,run_nat]
  have hc : (run φ u).comp C = φ := RingHom.ext (run_C φ u)
  simp only [map_add,change_run,change_comp,hc]

lemma shift_null (z : Points ι p s K) (f : Scalar ι s K) :
    (shift z f).coeff 0 = run (RingHom.id K) z f := by
  have he : (constantCoeff : Scalar ι s K →+* K) = run (RingHom.id K) (0 : Points ι p s K) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [run_C]
      simp
    rintro ⟨i,j⟩
    rw [run_X]
    simp
  rw [← constantCoeff_eq,he,shift_run]
  simp only [Pi.zero_apply,zero_add]
  rfl

def indets (p s : ℕ) (A : Type) [CommRing A] (i : ι) :
    W p (s+1) (MvPolynomial (Slot ι s) A) :=
  TruncatedWittVector.mk p (fun j => X (i,j))

lemma change_indets (φ : A →+* B) (i : ι) :
    change p (s+1) (MvPolynomial.map φ) (indets p s A i) = indets p s B i := by
  apply TruncatedWittVector.ext
  exact fun j => map_X φ (i,j)

def series (φ : K →+* A) (z : Points ι p s A) :
    Scalar ι s K →+* MvPolynomial (Slot ι s) A :=
  run (C.comp φ) (fun i => indets p s A i + change p (s+1) C (z i))

def jet (p : ℕ) [Fact p.Prime] (x : Expn ι s) (f : Scalar ι s K) :=
  (series C (vars p (s+1) K) f).coeff x

lemma series_nat (φ : K →+* A) (z : Points ι p s A) (ψ : A →+* B) (f : Scalar ι s K) :
    MvPolynomial.map ψ (series φ z f) = series (ψ.comp φ) (fun i => change p (s+1) ψ (z i)) f := by
  rw [series,run_nat,series]
  simp only [map_add,change_indets,change_comp,← RingHom.comp_assoc,map_comp_C]

lemma run_jet (φ : K →+* A) (z : Points ι p s A) (x : Expn ι s) (f : Scalar ι s K) :
    run φ z (jet p x f) = (series φ z f).coeff x := by
  have h : (run φ z).comp C = φ := RingHom.ext (run_C φ z)
  rw [jet,← coeff_map,series_nat,h]
  simp only [change_run]

lemma at_jet (z : Points ι p s K) (x : Expn ι s) (f : Scalar ι s K) :
    run (RingHom.id K) z (jet p x f) = (shift z f).coeff x := run_jet _ _ _ _

lemma shift_jet (z : Points ι p s K) (x : Expn ι s) (f : Scalar ι s K) :
    shift z (jet p x f) = jet p x (shift z f) := by
  conv_lhs => rw [shift]
  rw [run_jet,jet,series,series,shift_run]
  simp only [map_add,change_comp,add_assoc]

lemma jet_zero [Infinite K] (p : ℕ) [Fact p.Prime] (f : Scalar ι s K) : jet p 0 f = f := by
  apply run_ext p
  intro z
  rw [at_jet, shift_null]

lemma jet_mul [Infinite K] (p : ℕ) [Fact p.Prime] (f g : Scalar ι s K) (i : Slot ι s) :
    jet p (Finsupp.single i 1) (f*g) =
    f * jet p (Finsupp.single i 1) g + jet p (Finsupp.single i 1) f * g := by
  apply run_ext p
  intro z
  rw [map_add,map_mul,map_mul,at_jet,at_jet,at_jet,map_mul,PairedVariables.linear_mul,
    shift_null,shift_null]

lemma jet_add (p : ℕ) [Fact p.Prime] (f g : Scalar ι s K) (x : Expn ι s) :
    jet p x (f+g) = jet p x f + jet p x g := by
  simp [jet]

lemma jet_nil (p : ℕ) [Fact p.Prime] (x : Expn ι s) :
    jet p x (0 : Scalar ι s K) = 0 := by simp [jet]
end
end WittEvaluation
