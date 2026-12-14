import ResidueJets

/- Truncating a Witt Taylor expansion preserves selected divisors. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace JetCutoff
noncomputable section
open Classical Finset MvPolynomial WittTools WittGrading PivotEnergy WittEvaluation SignedWeights JetBounds
open SlotCounts (Slot Expn)
open Finsupp (weight)
open PivotChart UniversalResidues ResidueJets

variable {ι H Q K A α : Type} [Field K] [CommRing A]
variable {p s b n N : ℕ} [Fact p.Prime] {f : Scalar ι s K}
variable {c : Chart ι H Q}

abbrev Expr (α : Type) (p s : ℕ) (K : Type) [Field K] := WP p (s+1) (Slot α s) K
abbrev Tuple (ι α : Type) (p s : ℕ) (K : Type) [Field K] := ι → Expr α p s K
variable {v u : Tuple ι α p s K} {w : Slot α s → ℤ}

def prodSlots (u : Tuple ι α p s K) (x : Expn ι s) :=
  x.prod (fun i r => ((u i.1).coeff i.2)^r)

def term (v u : Tuple ι α p s K) (f : Scalar ι s K) (x : Expn ι s) :=
  subst v (jet p x f) * prodSlots u x

def cutAt (N : ℕ) (v u : Tuple ι α p s K) (f : Scalar ι s K) :=
  ∑ x ∈ (series C v f).support with weight (SlotCounts.wt p) x ≤ N, term v u f x

lemma full (v u : Tuple ι α p s K) (f : Scalar ι s K) :
    subst (v+u) f = ∑ x ∈ (series C v f).support, term v u f x := by
  let L := eval (fun j : Slot ι s => (u j.1).coeff j.2)
  have hc : L.comp C = RingHom.id _ := RingHom.ext fun a => eval_C a
  have hi (i : ι) : change p (s+1) L (indets p s (Scalar α s K) i) = u i := by
    apply TruncatedWittVector.ext
    exact fun j => eval_X (f := fun j : Slot ι s => (u j.1).coeff j.2) (i,j)
  have he : L (series C v f) = subst (v+u) f := by
    rw [series,run_nat]
    simp only [← RingHom.comp_assoc,hc,change_comp,map_add,hi,RingHom.id_comp]
    change run C (u+v) f = run C (v+u) f
    rw [add_comm]
  rw [← he]
  conv_lhs => rw [← support_sum_monomial_coeff (series C v f),map_sum]
  apply sum_congr rfl
  intro x _
  rw [term,show subst v (jet p x f) = _ from run_jet C v x f]
  exact eval_monomial

omit [Fact p.Prime] in
lemma prod_bound {m r : ℤ} (h : ∀ i, Gr w m r (u i)) (x : Expn ι s) :
    Bound w (weight (place (fun _ => m) r p) x) (prodSlots u x) := by
  rw [prodSlots,Finsupp.prod,Finsupp.weight_apply,Finsupp.sum]
  simp only [nsmul_eq_mul]
  exact Bound.prod fun i _ => (h i.1 i.2).pow (x i)

lemma discarded {z : Points α p s K}
    (h : ∀ i, Gr (low p) (-1) 0 (change p (s+1) (shift z) (u i))) (N : ℕ)
    (v : Tuple ι α p s K) (f : Scalar ι s K) :
    High z ((N:ℤ)+1) (subst (v+u) f - cutAt N v u f) := by
  rw [full,cutAt,← sum_filter_add_sum_filter_not _ (fun x => weight (SlotCounts.wt p) x ≤ N)
    (term v u f),add_sub_cancel_left,High,map_sum]
  apply Bound.sum
  intro x hx
  have he : High z (weight (deg p) x) (prodSlots u x) := by
    rw [High,← low_eq]
    have hm : shift z (prodSlots u x) = prodSlots (fun i => change p (s+1) (shift z) (u i)) x := by
      simp only [prodSlots,Finsupp.prod,map_prod,map_pow,change_apply]
    rw [hm]
    exact prod_bound h x
  have hd := (mem_filter.mp hx).2
  apply ((High.nonneg z (subst v (jet p x f))).mul he).mono
  rw [w_deg]
  omega

omit [Fact p.Prime] in
lemma rescale {a d : ℤ} (hf : Bound (deg p) d f) (ha : 0 ≤ a)
    (hv : ∀ i, Gr w a 0 (v i)) : Bound w (a*d) (subst v f) := by
  have he : (fun i : Slot ι s => a * deg p i) = place (fun _ => a) 0 p := by
    funext i
    simp [deg,place]
  have hh := hf.scale ha
  rw [he] at hh
  exact substitute hh hv

lemma cut_divisor [Fintype Q] [CharP K p] (hf : Uniform c p b f)
    (v : Tuple ι α p s K) (t : Tuple Q α p s K) (g : Expr α p s K) (y : Tuple H α p s K)
    (hn : (s+1)*N + n ≤ b) (u : Tuple ι α p s K) :
    g.coeff 0 ^ n ∣ cutAt N (fill c v t g y) u f := by
  apply Finset.dvd_sum
  intro x hx
  have he := (mem_filter.mp hx).2
  apply dvd_mul_of_dvd_left
  exact uniform_jet hf x ((Nat.add_le_add_right (Nat.mul_le_mul_left _ he) n).trans hn)
    _ _ _ _ _

variable [CharP K p] [Infinite K]

lemma cut_degree {a d : ℤ} (hf : Bound (deg p) d f) (ha : 0 ≤ a)
    (hv : ∀ i, Gr w a 0 (v i)) (hu : ∀ i, Gr w a 0 (u i)) (N : ℕ) :
    Bound w (a*d) (cutAt N v u f) := by
  apply Bound.sum
  intro x _
  have he : place (fun _ => a) 0 p = (fun i : Slot ι s => a * deg p i) := by
    funext i
    simp [deg,place]
  have hx : Bound (deg p) (d - weight (deg p) x) (jet p x f) :=
    jet_bound (p := p) 1 hf x
  have ht := (rescale hx ha hv).mul (prod_bound hu x)
  rw [he,stat_mul,mul_sub,sub_add_cancel] at ht
  exact ht

lemma cut_energy {d : ℤ} (hf : Bound (en p) d f)
    (hv : ∀ i, Gr w 0 1 (v i)) (hu : ∀ i, Gr w 0 1 (u i)) (N : ℕ) :
    Bound w d (cutAt N v u f) := by
  apply Bound.sum
  intro x _
  have ht := (substitute (jet_energy hf x) hv).mul (prod_bound hu x)
  exact ht.mono (le_of_eq (sub_add_cancel _ _))

end
end JetCutoff
