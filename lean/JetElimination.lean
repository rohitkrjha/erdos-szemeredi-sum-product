import QuotientStep
import RootJets

/- Eliminate one level of tangent operators while retaining high index.
Each nontrivial step costs a single derivative one level lower. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace JetElimination
noncomputable section
open Classical Finset MvPolynomial WittTools WittGrading PivotEnergy WittEvaluation SignedWeights JetBounds
open SlotCounts (Slot Expn)
open WittTangents RootJets QuotientStep

variable {ι K : Type} [Field K] {p s n a : ℕ} [Fact p.Prime]
variable {f g : Scalar ι s K} {d e b : ℤ} {Y : Set (Slot ι s)}
variable {z : Points ι p s K} {S : Set (Points ι p s K)} {k l : Fin (s+1)} {i : ι}

def Killed (p : ℕ) [Fact p.Prime] (Y : Set (Slot ι s)) (f : Scalar ι s K) :=
  ∀ u ∈ Y, T p u f = 0

lemma Killed.mono (h : Killed p Y f) {Z} (hz : Z ⊆ Y) : Killed p Z f :=
  fun u hu => h u (hz hu)

lemma Killed.insert (h : Killed p Y f) {u} (hu : T p u f = 0) : Killed p (insert u Y) f := by
  rintro v (rfl | hv)
  · exact hu
  exact h v hv

variable [Infinite K]
lemma law (u : Slot ι s) : Leibniz (T p u (K := K)) :=
  ⟨T_zero _,T_sub u,T_mul u⟩

lemma Killed.iterate (h : Killed p Y f) (u : Slot ι s) (n : ℕ) : Killed p Y ((T p u)^[n] f) := by
  intro v hv
  have hc : Function.Commute (T p v (K := K)) (T p u) := T_comm v u
  rw [hc.iterate_right n f,h v hv]
  exact Function.iterate_fixed (T_zero _) _

lemma Killed.brack (h : Killed p Y f) (k : Killed p Y g) (u : Slot ι s) :
    Killed p Y (bracket (T p u) g f) :=
  fun v hv => (law v).kill (law u) (T_comm v u) (k v hv) (h v hv)

lemma Killed.pow (h : Killed p Y f) (r : ℕ) : Killed p Y (f^r) := by
  induction r with
  | zero =>
    intro v _
    rw [pow_zero,← map_one (C : K →+* Scalar ι s K),T_C]
  | succ r ih =>
    intro v hv
    rw [pow_succ,T_mul,ih v hv,h v hv,mul_zero,zero_mul,add_zero]

structure Live (S : Set (Points ι p s K)) (Y : Set (Slot ι s)) (d e : ℤ)
    (f : Scalar ι s K) : Prop where
  nz : f ≠ 0
  degree : Bound (deg p) d f
  high : ∀ z ∈ S, High z e f
  killed : Killed p Y f

omit [Infinite K] in
lemma Live.mono (h : Live S Y d e f) {d' e' : ℤ} (hd : d ≤ d') (he : e' ≤ e) :
    Live S Y d' e' f :=
  ⟨h.nz,h.degree.mono hd,fun z hz => (h.high z hz).mono he,h.killed⟩

omit [Infinite K] in
lemma Live.add (h : Live S Y d e f) {v} (hv : T p v f = 0) :
    Live S (insert v Y) d e f := { h with killed := h.killed.insert hv }

omit [Infinite K] [Fact p.Prime] in
lemma degree_nn (h : Bound (deg p) d f) (hf : f ≠ 0) : 0 ≤ d := by
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  apply le_trans _ (h x hx)
  rw [w_deg]; positivity

variable [CharP K p]
lemma iter_degree (h : Bound (deg p) d f) (i : ι) (k : Fin (s+1)) (r : ℕ) :
    Bound (deg p) (d - r * (p:ℤ)^k.val) ((T p (i,k))^[r] f) := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact (T_bound ih i k).mono (le_of_eq (by push_cast; ring))

lemma iter_high (h : High z e f) (i : ι) (k : Fin (s+1)) (r : ℕ) :
    High z (e - r * (p:ℤ)^k.val) ((T p (i,k))^[r] f) := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact (T_high ih i k).mono (le_of_eq (by push_cast; ring))

lemma brack_high (h : High z e f) (g : Scalar ι s K) (i : ι) (k : Fin (s+1)) :
    High z (e - (p:ℤ)^k.val) (bracket (T p (i,k)) g f) := by
  apply High.sub
  · exact ((High.nonneg z g).mul (T_high h i k)).mono (by omega)
  exact ((High.nonneg z _).mul h).mono (by rw [zero_add]; exact sub_le_self _ (by positivity))

lemma brack_degree (h : Bound (deg p) d f) (hg : Bound (deg p) d g) (i : ι) (k : Fin (s+1)) :
    Bound (deg p) (2*d) (bracket (T p (i,k)) g f) := by
  have he : d - (p:ℤ)^k.val ≤ d := sub_le_self _ (by positivity)
  apply Bound.sub
  · exact (hg.mul (T_bound h i k)).mono (by omega)
  exact ((T_bound hg i k).mul h).mono (by omega)

lemma lower_once (hs : l.val = k.val + 1) (h : Live S Y d e f)
    (hn : (T p (i,l))^[n+1+1] f = 0) :
    ∃ g, Live S Y (2*d) (e - (p:ℤ)^k.val) g ∧ (T p (i,l))^[n+1] g = 0 := by
  let r := (T p (i,l))^[n+1] f
  by_cases hr : r = 0
  · have := degree_nn h.degree h.nz
    exact ⟨f,h.mono (by omega) (sub_le_self _ (by positivity)),hr⟩
  have hf : T p (i,l) f ≠ 0 := by
    intro he
    apply hr
    unfold r
    rw [Function.iterate_succ_apply,he]
    exact Function.iterate_fixed (T_zero _) _
  have he : T p (i,l) r = 0 := by rwa [Function.iterate_succ_apply'] at hn
  have hd : Bound (deg p) d r := (iter_degree h.degree i l (n+1)).mono (sub_le_self _ (by positivity))
  refine ⟨bracket (T p (i,k)) r f,⟨?_,brack_degree h.degree hd i k,
    fun z hz => brack_high (h.high z hz) _ _ _,?_⟩,?_⟩
  · exact (law _).nonzero (advance i hs) hr he hf
  · exact h.killed.brack (h.killed.iterate _ _) _
  exact (law _).lower (law _) (T_comm _ _) he rfl

lemma lower_all (hs : l.val = k.val + 1) (h : Live S Y d e f)
    (hn : (T p (i,l))^[n+1] f = 0) :
    ∃ g, Live S (insert (i,l) Y) (2^n * d) (e - n * (p:ℤ)^k.val) g := by
  induction n generalizing f d e with
  | zero =>
    exact ⟨f,by simpa using h.add (show T p (i,l) f = 0 from hn)⟩
  | succ n ih =>
    obtain ⟨g,hg,hn'⟩ := lower_once hs h hn
    obtain ⟨t,ht⟩ := ih hg hn'
    exact ⟨t,ht.mono (by rw [pow_succ,mul_assoc]) (le_of_eq (by push_cast; ring))⟩

lemma chain_end (h : Bound (deg p) (a*(p:ℤ)^l.val) f) (i : ι) :
    (T p (i,l))^[a+1] f = 0 := by
  by_contra hne
  have ht := degree_nn (iter_degree h i l (a+1)) hne
  have hp := (Fact.out : Nat.Prime p).pos
  have hv : 0 < (p:ℤ)^l.val := by positivity
  push_cast at ht
  linarith

noncomputable def cost (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => 2^(cost a n) * cost a n + 2*cost a n

def level (B : Finset ι) (k : Fin (s+1)) : Set (Slot ι s) :=
  (fun i => (i,k)) '' (B : Set ι)

omit [CharP K p] [Infinite K] in
lemma level_insert (B : Finset ι) (k : Fin (s+1)) (i : ι) :
    level (insert i B) k = insert (i,k) (level B k) := by
  simp [level]

lemma remove_level (hs : l.val = k.val + 1)
    (h : Live S ∅ (a * (p:ℤ)^l.val) e f) (B : Finset ι) :
    ∃ g, Live S (level B l) (cost a B.card * (p:ℤ)^l.val)
        (e - cost a B.card * (p:ℤ)^k.val) g := by
  induction B using Finset.induction_on with
  | empty =>
    simp only [card_empty,cost,level,coe_empty,Set.image_empty]
    exact ⟨f,h.mono le_rfl (sub_le_self _ (by positivity))⟩
  | @insert i B hi ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨G,hG⟩ := lower_all hs hg (chain_end hg.degree i)
    rw [level_insert,card_insert_of_notMem hi,cost]
    refine ⟨G,hG.mono ?_ ?_⟩
    · push_cast
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
    · push_cast
      rw [sub_sub,← two_mul,← mul_assoc]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (by positivity)) _

lemma remove_base (h : Live S Y d e f) (hl : ∀ i, (i,l) ∈ Y) (B : Finset ι) :
    ∃ g, Live S (level B 0 ∪ Y) d (e - B.card * (p:ℤ)^l.val) g := by
  induction B using Finset.induction_on with
  | empty =>
    simp only [card_empty,level,coe_empty,Set.image_empty,Set.empty_union,Nat.cast_zero,zero_mul,
      sub_zero]
    exact ⟨f,h⟩
  | @insert i B hi ih =>
    obtain ⟨g,hg⟩ := ih
    have he : (T p (i,0))^[p^l.val+1] g = 0 := by
      rw [Function.iterate_succ_apply',power_base,hg.killed _ (.inr (hl i)),T_zero]
    obtain ⟨r,hr,hn,he⟩ := QuotientStep.maximal hg.nz he
    rw [level_insert,Set.insert_union,card_insert_of_notMem hi]
    refine ⟨_,⟨hn,(iter_degree hg.degree i 0 r).mono (sub_le_self _ (by positivity)),
      fun z hz => (iter_high (hg.high z hz) i 0 r).mono ?_,
      (hg.killed.iterate _ _).insert he⟩⟩
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,Fin.val_zero,pow_zero,mul_one,sub_sub]
    gcongr
    exact_mod_cast hr

end
end JetElimination
