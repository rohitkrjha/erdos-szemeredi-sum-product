import MaskExpansion

/- From a fixed list to any of its admitted central translates.
The length is a monomial in q. Its coefficient and exponent
are fixed before q or the field is selected. -/
set_option autoImplicit false
set_option maxHeartbeats 940000
namespace HubRoutes
noncomputable section
open Classical Finset SubsetShift SubsetBox SectionRoutes UniformLists RouteMoves
  DyadicPlan JetHeights MaskExpansion

variable {ι I D : Type} [DecidableEq ι] [Fintype ι] {P : Budget}
  {q r k j h c C : ℕ} {t : ℤ}

lemma initial (hq : 2^(r+h) ∣ q) : 2^r ∣ q :=
  (pow_dvd_pow _ (Nat.le_add_right _ _)).trans hq

lemma losses (hq : 2^(r+h) ∣ q) :
    ∑ i ∈ range h, q / divisor r i h ≤ 4 * (q/2^r) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^(r+h) by positivity)
  rw [sum_mul]
  calc
    _ = ∑ i ∈ range h, q * 2^(h - window i h) := by
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      have he : 2^(r+h) = divisor r i h * 2^(h - window i h) := by
        rw [divisor,← pow_add]
        congr 1
        unfold window
        omega
      rw [he,← mul_assoc,Nat.div_mul_cancel ((DyadicPlan.divides r hi).trans hq)]
    _ ≤ _ := by
      rw [← mul_sum]
      refine (Nat.mul_le_mul_left _ (clearance h)).trans_eq ?_
      rw [pow_add (2:ℕ) r h,mul_assoc 4 (q / 2^r),← mul_assoc (q / 2^r),Nat.div_mul_cancel (initial hq)]
      ring

def level (ι : Type) [Fintype ι] (r : ℕ) := side ι r 0 0

abbrev Alphabet (ι : Type) [DecidableEq ι] [Fintype ι] (r : ℕ) := Mask ι (level ι r)

def multiplier (ι : Type) [DecidableEq ι] [Fintype ι] (c r h : ℕ) :=
  allCopies ι c r h h

def count (ι : Type) [DecidableEq ι] [Fintype ι] (c r h q : ℕ) :=
  multiplier ι c r h * q^(h*turns ι)

def highFee (ι : Type) [Fintype ι] (c : ℕ) :=
  turns ι * SubsetWords.length ι * JetHeights.cycle ι c

def height (ι : Type) [Fintype ι] (c r h : ℕ) :=
  highFee ι c * (2^r)^4 * unitSize r h

def lowFee (ι : Type) [DecidableEq ι] [Fintype ι] (C : ℕ) :=
  turns ι * (SubsetWords.length ι * (mismatch ι+(C+1)+mismatch ι) + mismatch ι) * 4

def indexed (ι : Type) [DecidableEq ι] [Fintype ι] (r : ℕ) := @point ι _ _ (level ι r)

theorem outward (hs : Start ι P r) (hq : 2^(r+h) ∣ P.q) :
    Road P (indexed ι r) (indexed ι (unitSize r h)) (count ι P.c r h P.q)
      (height ι P.c r h * P.q) (lowFee ι P.C * (P.q / 2^r)) := by
  have ht := cycles hs hq le_rfl
  have he : side ι r h 0 = level ι (unitSize r h) := by
    simp [level,side,jump,unitSize]
  rw [he] at ht
  refine increase ht ?_ ?_
  · exact (Nat.mul_le_mul_left _ (total_fee ι hs.pos h P.c P.q)).trans_eq
      (by unfold height highFee; ring)
  exact (Nat.mul_le_mul_left _ (losses hq)).trans_eq
    (by unfold lowFee chargeAll charge; ring)

def shifted (ι : Type) [DecidableEq ι] [Fintype ι] (k : ℕ) (t : ℤ) :=
  fun x : Alphabet ι k => point x * middle t

def accepted (ι : Type) [Fintype ι] (r k : ℕ) (t : ℤ) :=
  SubsetBounds.loss ι * t.natAbs * 2^r ≤ level ι k

lemma center (hq : 2^r ∣ P.q) (ht : accepted ι r k t) :
    Road P (indexed ι k) (shifted ι k t)
      (Fintype.card (Alphabet ι k)) 0 (mismatch ι * (P.q / 2^r)) := by
  have hn : Nonempty (Alphabet ι k) := inhabited_mask _ (side_pos ..)
  have hf : Fits (level ι k) 1 (2^r) (fun x : G ι ℤ => x * middle t) :=
    SubsetBox.shift (side_pos ..) (by rw [one_mul]; exact ht)
  exact UniformLists.extend (x:=indexed ι k) (y:=shifted ι k t)
    (same _) (same _) (matched hf hq id)

def roundFee (ι : Type) [DecidableEq ι] [Fintype ι] (C : ℕ) :=
  lowFee ι C + mismatch ι + lowFee ι C

lemma translated {x y : D → G ι ℤ} [Fintype D] [DecidableEq D]
    {a l : ℕ} (h : Route P x y a l) (t : ℤ) :
    Route P (fun i => x i * middle t) (fun i => y i * middle t) a l := by
  simpa only [middle_comm] using SectionRoutes.translate h (middle t)

theorem round_trip (hs : Start ι P r) (hq : 2^(r+h) ∣ P.q)
    (ht : accepted ι r (unitSize r h) t)
    [Fintype D] [DecidableEq D] [Nonempty D]
    (hd : count ι P.c r h P.q ∣ Fintype.card D)
    {f : D → Alphabet ι r} (hf : Uniform f) :
    Route P (indexed ι r ∘ f) (shifted ι r t ∘ f)
      (2 * height ι P.c r h * P.q) (roundFee ι P.C * (P.q/2^r)) := by
  have ho := outward hs hq
  have he := ho.dst.trans hd
  obtain ⟨g,hg⟩ := form he
  obtain ⟨ha,hb⟩ := ho.use hd f g hf hg
  have hc := ((center (initial hq) ht).use he g g hg hg).1
  have hh := concatenate (concatenate ha hc) (translated hb t)
  rw [add_zero,← two_mul,← mul_assoc] at hh
  rwa [roundFee,add_mul,add_mul]

omit [DecidableEq ι] in
lemma bigger (hs : Start ι P r) (hk : r ≤ k) : Start ι P k :=
  let le := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  ⟨hs.pos.trans_le hk,hs.degree.trans le,hs.tolerance.trans le,hs.box.trans le,hs.corner.trans le⟩

omit [DecidableEq ι] in
lemma at_hub (hs : Start ι P r) (h : ℕ) : Start ι P (unitSize r h) :=
  bigger hs ((Nat.le_add_right _ _).trans (big hs.pos h))

omit [DecidableEq ι] in
lemma admitted (hs : Start ι P r) (ht : t.natAbs ≤ 2^(unitSize r h)) :
    accepted ι r (unitSize r h) t := by
  have hk : r ≤ unitSize r h := (Nat.le_add_right _ _).trans (big hs.pos h)
  have hv := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  refine (Nat.mul_le_mul (Nat.mul_le_mul (hs.box.trans hv) ht) hv).trans ?_
  unfold level side jump
  rw [← pow_add,← pow_add,← pow_mul,show unitSize (unitSize r h) 0 = unitSize r h by simp [unitSize]]
  apply Nat.pow_le_pow_right (by decide)
  unfold width
  rw [add_zero,mul_add]
  omega

end
end HubRoutes
