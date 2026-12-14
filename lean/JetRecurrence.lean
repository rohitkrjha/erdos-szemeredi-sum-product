import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- An integer recurrence for interpolation with many Taylor
coefficients at consecutive nodes. No division in a residue field
is needed to construct the polynomials. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
namespace JetRecurrence
noncomputable section
open Classical Finset Polynomial

variable {m l a b : ℕ} {P Q : ℤ[X]}

def node (i : Fin m) : ℤ := i.val
def term (t : ℤ) (k : ℕ) (P : ℤ[X]) := (taylor t P).coeff k
def shift (i : Fin m) : ℤ[X] := X - C (node i)

lemma at_base (u : Fin m) (h k : ℕ) :
    term (node u) k (shift u ^ h) = if k = h then 1 else 0 := by
  rw [term,shift,taylor_pow,map_sub,taylor_X,taylor_C,add_sub_cancel_right,coeff_X_pow]

lemma scaled (t : ℤ) (k : ℕ) (c : ℤ) (P : ℤ[X]) :
    term t k (C c * P) = c * term t k P := by
  rw [term,taylor_mul,taylor_C,coeff_C_mul,term]

lemma difference (t : ℤ) (k : ℕ) (P Q : ℤ[X]) :
    term t k (P-Q) = term t k P - term t k Q := by
  simp [term]

lemma recurrence (t : ℤ) (k : ℕ) (i : Fin m) (P : ℤ[X]) :
    term t k (shift i * P) =
      (if k = 0 then 0 else term t (k-1) P) + (t-node i)*term t k P := by
  unfold term shift
  rw [taylor_mul,map_sub,taylor_X,taylor_C,sub_mul,add_mul,coeff_sub,
    coeff_add,coeff_C_mul,coeff_C_mul]
  cases k with
  | zero =>
    rw [ite_eq_left rfl,coeff_X_mul_zero]
    ring
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k),Nat.succ_sub_one,coeff_X_mul]
    ring

lemma narrow (t : ℤ) (b : ℕ) (hp : ∀ i, (term t i P).natAbs ≤ b) (j : Fin m)
    (k : ℕ) :
    (term t k (shift j * P)).natAbs ≤ (t.natAbs + m + 1)*b := by
  have hn : (t-node j).natAbs ≤ t.natAbs + m :=
    (Int.natAbs_sub_le _ _).trans (Nat.add_le_add_left (by simp [node]) _)
  rw [recurrence]
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_mul,add_mul,one_mul,add_comm _ b]
  exact Nat.add_le_add (by split; simp; exact hp _) (Nat.mul_le_mul hn (hp _))

lemma shift_bound (t : ℤ) (j : Fin m) (l k : ℕ) :
    (term t k (shift j ^ l)).natAbs ≤ (t.natAbs+m+1)^l := by
  induction l generalizing k with
  | zero =>
    rw [pow_zero,term,← C_1 (R:=ℤ),taylor_C,coeff_C,pow_zero]
    split <;> simp
  | succ l ih =>
    rw [pow_succ',pow_succ']
    exact narrow _ _ ih _ _

lemma clear {i j : Fin m} (hne : i ≠ j) :
    ∃ d : ℤ, d.natAbs ≤ m.factorial ∧ d * (node j-node i) = (m.factorial:ℤ) := by
  have hn : 0 < (node j-node i).natAbs := by
    have h := mt Fin.ext hne
    unfold node
    omega
  have ht : (node j-node i).natAbs ≤ m := by unfold node; omega
  have hd : node j-node i ∣ (m.factorial:ℤ) := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact Nat.dvd_factorial hn ht
  obtain ⟨d,hd⟩ := hd
  have hz : (m.factorial:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero m)
  refine ⟨d,?_,by rw [mul_comm,← hd]⟩
  have hdv : d ∣ (m.factorial:ℤ) := by rw [hd]; exact dvd_mul_left _ _
  simpa using Int.natAbs_le_of_dvd_ne_zero hdv hz

def budget (m : ℕ) (t : ℤ) := 2*m.factorial*(t.natAbs+m+1)

structure Modest (m l : ℕ) (P : ℤ[X]) : Prop where
  deg : P.natDegree < l
  height : ∀ t k, (term t k P).natAbs ≤ budget m t ^ l

lemma seed (u : Fin m) (hb : b < l) :
    Modest m l (C ((m.factorial:ℤ)^l) * shift u^b) := by
  constructor
  · have hd : (shift u).natDegree = 1 := natDegree_X_sub_C _
    refine lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans natDegree_pow_le) ?_
    rw [hd,mul_one]
    exact hb
  intro t k
  rw [scaled,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,budget,mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide)) _)
    ((shift_bound t u b k).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hb.le))

lemma vanish (m : ℕ) (hl : 0 < l) : Modest m l 0 := by
  constructor
  · simpa
  · simp [term]

lemma splice (i j : Fin m) {d : ℤ} (hd : d.natAbs ≤ m.factorial)
    (hp : Modest m l P) (hq : Modest m l Q) :
    Modest m (l+1) (C d * (shift i * P - shift j * Q)) := by
  constructor
  · have hh {k : Fin m} {R : ℤ[X]} (hr : Modest m l R) :
        (shift k * R).natDegree < l+1 := by
      apply lt_of_le_of_lt natDegree_mul_le
      rw [shift,natDegree_X_sub_C,add_comm]
      exact Nat.add_lt_add_right hr.deg 1
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _)
      (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (hh hp) (hh hq)))
  intro t k
  rw [scaled,difference,Int.natAbs_mul]
  refine (Nat.mul_le_mul hd ((Int.natAbs_sub_le _ _).trans
    (Nat.add_le_add (narrow t _ (hp.height t) i k) (narrow t _ (hq.height t) j k)))).trans ?_
  unfold budget
  rw [pow_succ]
  exact le_of_eq (by ring)

def decrease (n : Fin m → ℕ) (i : Fin m) (k : Fin m) :=
  if k = i then n k-1 else n k

lemma decrement {n : Fin m → ℕ} {i : Fin m} (hi : 0 < n i) :
    (∑ k, decrease n i k) + 1 = ∑ k, n k := by
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ n (mem_univ i),add_assoc]
  congr 1
  · exact sum_congr rfl fun k hk => ite_eq_right (mem_erase.mp hk).1
  · simp [decrease]; omega

def Agrees (n : Fin m → ℕ) (f : Fin m → ℕ → ℤ) (P : ℤ[X]) :=
  ∀ u k, k < n u → term (node u) k P = f u k

lemma increase {n : Fin m → ℕ} {i u : Fin m} {f : Fin m → ℕ → ℤ}
    (hp : Agrees (decrease n i) f P) {k : ℕ} (hk : k < n u) :
    term (node u) k (shift i * P) =
      (if k = 0 then 0 else f u (k-1)) + (node u-node i)*f u k := by
  rw [recurrence]
  congr 1
  · split
    · rfl
    · exact hp _ _ (by unfold decrease; split <;> omega)
  by_cases h : u = i
  · simp [h]
  rw [hp u k (by simpa [decrease,h])]

def impulse (l : ℕ) (u : Fin m) (h : ℕ) (v : Fin m) (k : ℕ) : ℤ :=
  if v = u ∧ k = h then (m.factorial:ℤ)^l else 0

theorem interpolate (u : Fin m) (a : ℕ) {n : Fin m → ℕ} (hl : 0 < l)
    (hs : (∑ i, n i) = l) : ∃ P, Modest m l P ∧ Agrees n (impulse l u a) P := by
  induction l generalizing n with
  | zero => omega
  | succ l ih =>
    by_cases ha : a < n u
    · by_cases hex : ∃ j, j ≠ u ∧ 0 < n j
      · obtain ⟨j,hj,hp⟩ := hex
        have hu : 0 < n u := by omega
        have hx := decrement hu
        have hy := decrement hp
        have hsu : (∑ i, decrease n u i) = l := by omega
        have hsj : (∑ i, decrease n j i) = l := by omega
        have hpos : 0 < l := by
          rw [← hsu]
          refine lt_of_lt_of_le (show 0 < decrease n u j from by simpa [decrease,hj]) ?_
          exact single_le_sum (f:=decrease n u) (fun _ _ => Nat.zero_le _) (mem_univ j)
        obtain ⟨P,bP,hP⟩ := ih hpos hsu
        obtain ⟨Q,bQ,hQ⟩ := ih hpos hsj
        obtain ⟨d,hd,he⟩ := clear hj.symm
        refine ⟨_,splice u j hd bP bQ,?_⟩
        intro v k hk
        rw [scaled,difference,increase hP hk,increase hQ hk]
        have he' : impulse (l+1) u a v k = m.factorial * impulse l u a v k := by
          unfold impulse
          split <;> simp [pow_succ']
        rw [he',← he]
        ring
      push Not at hex
      have hh : a < l+1 :=
        ha.trans_le ((single_le_sum (f:=n) (fun _ _ => Nat.zero_le _) (mem_univ u)).trans_eq hs)
      refine ⟨_,seed u hh,?_⟩
      intro v k hk
      have hv : v = u := by by_contra he; have := hex v he; omega
      subst v
      rw [scaled,at_base,impulse]
      simp only [true_and]
      split <;> simp
    refine ⟨0,vanish _ hl,?_⟩
    intro v k hk
    have he : ¬(v = u ∧ k = a) := by rintro ⟨rfl,rfl⟩; omega
    simp [term,impulse,he]

abbrev Index (m b : ℕ) := Fin m × Fin b

theorem uniform (u : Index m b) :
    ∃ P, Modest m (m*b) P ∧ ∀ v : Index m b, term (node v.1) v.2.val P =
      if v = u then (m.factorial:ℤ)^(m*b) else 0 := by
  have h := Nat.mul_pos (Nat.zero_lt_of_lt u.1.isLt) (Nat.zero_lt_of_lt u.2.isLt)
  obtain ⟨P,hP,hQ⟩ := interpolate u.1 u.2.val (n:=fun _ => b) h (by simp)
  refine ⟨P,hP,?_⟩
  intro v
  rw [hQ v.1 v.2.val v.2.isLt,impulse]
  simp [Prod.ext_iff,Fin.val_inj]

end
end JetRecurrence
