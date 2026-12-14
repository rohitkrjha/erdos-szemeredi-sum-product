import SubsetShift
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/- Exact words for integer masks. A bracket introduces a new
coordinate with no higher correction terms. -/
set_option autoImplicit false
set_option maxHeartbeats 530000
namespace SubsetWords
noncomputable section
open Classical Finset SubsetShift

variable {ι : Type} [DecidableEq ι] {L a b c n : ℕ} {g h : G ι ℤ}
abbrev Letter (ι : Type) := Option ι × ℤ

def act (x : Letter ι) : G ι ℤ := move x.1 x.2

def Word (L n : ℕ) (g : G ι ℤ) :=
  ∃ l : List (Letter ι), l.length ≤ n ∧ (∀ x ∈ l, x.2.natAbs ≤ L) ∧ (l.map act).prod = g

lemma empty : Word L n (1 : G ι ℤ) := ⟨[],by simp⟩
lemma single (i : Option ι) {r : ℤ} (hr : r.natAbs ≤ L) : Word L 1 (move i r) :=
  ⟨[(i,r)],by simp [act,hr]⟩

lemma enlarge (hw : Word L a g) (ha : a ≤ b) : Word L b g := by
  obtain ⟨l,hl,hb,hg⟩ := hw
  exact ⟨l,hl.trans ha,hb,hg⟩

lemma join (hw : Word L a g) (hv : Word L b h) : Word L (a+b) (g*h) := by
  obtain ⟨l,hl,hb,rfl⟩ := hw
  obtain ⟨m,hm,hc,rfl⟩ := hv
  refine ⟨l++m,by simp;omega,fun x hx => (List.mem_append.mp hx).elim (hb x) (hc x),?_⟩
  simp

def flipLetter (x : Letter ι) : Letter ι := (x.1,-x.2)

lemma reverse (hw : Word L a g) : Word L a g⁻¹ := by
  obtain ⟨l,hl,hb,rfl⟩ := hw
  refine ⟨l.reverse.map flipLetter,by simpa,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    simpa [flipLetter] using hb y (List.mem_reverse.mp hy)
  clear hl hb
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.reverse_cons,List.map_append,List.map_append,List.prod_append,ih]
    simp [act,flipLetter,move_inv]

noncomputable def cost : ℕ → ℕ
  | 0 => 1
  | k+1 => 4*cost k+4

lemma cost_next (n : ℕ) : cost (n+1) = 4*cost n+4 := rfl

lemma cost_mono : Monotone cost := by
  apply monotone_nat_of_le_succ
  intro n
  rw [cost_next]
  omega

lemma times (i : ι) (I : Finset ι) (hi : i ∉ I)
    {u t : ℤ} (hw : Word L n (tr (unit I u))) (ht : t.natAbs ≤ L) :
    Word L (2*n+2) (tr (unit (insert i I) (u*t))) := by
  have hm := single (some i) ht
  rw [← bracket i I hi]
  exact enlarge (join (join (join hm hw) (reverse hm)) (reverse hw)) (by omega)

lemma unit_sum (I : Finset ι) (u t : ℤ) :
    tr (unit I u) * tr (unit I t) = tr (unit I (u+t)) := by
  rw [tr_add]
  congr 1
  funext J
  by_cases h : J = I <;> simp [unit,h]

lemma digit (hL : 0 < L) (I : Finset ι) (x : ℕ) (hx : x < L^(I.card+1)) :
    Word L (cost I.card) (tr (unit I (x:ℤ))) := by
  induction I using Finset.induction_on generalizing x with
  | empty =>
    change Word L 1 (move (ι:=ι) none (x:ℤ))
    apply single
    simpa using (show x ≤ L from (by simpa using hx : x < L).le)
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi] at hx ⊢
    have hr := Nat.mod_lt x hL
    have hq : x / L < L^(I.card+1) := by
      rw [Nat.div_lt_iff_lt_mul hL]
      simpa [pow_succ] using hx
    have hl : L ≤ L^(I.card+1) := Nat.le_self_pow (by omega) _
    have hw := times i I hi (ih (x % L) (hr.trans_le hl)) (t:=1) (by simp;omega)
    have hv := times i I hi (ih (x / L) hq) (t:=L) (by simp)
    have he := join hw hv
    rw [unit_sum,mul_one,← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div'] at he
    exact enlarge he (by rw [cost_next];omega)

lemma sum_point {A B : Type} (s : Finset A) (f : A → B → ℤ) (j : B) :
    (∑ a ∈ s, f a) j = ∑ a ∈ s, f a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => simp [sum_insert h,ih]

lemma all_tr (z : Coef ι ℤ) (S : Finset (Finset ι))
    (hw : ∀ I ∈ S, Word L n (tr (unit I (z I)))) :
    Word L (S.card*n) (tr (∑ I ∈ S, unit I (z I))) := by
  induction S using Finset.induction_on with
  | empty =>
    have h : tr (ι:=ι) (0 : Coef ι ℤ) = 1 := rfl
    rw [sum_empty,h]
    exact empty
  | @insert I S h ih =>
    rw [sum_insert h,← tr_add,card_insert_of_notMem h,add_mul,one_mul,add_comm]
    exact join (hw _ (mem_insert_self ..)) (ih fun J hJ => hw J (mem_insert_of_mem hJ))

lemma all_lin (x : ι → ℤ) (S : Finset ι)
    (hw : ∀ i ∈ S, (x i).natAbs ≤ L) :
    Word L S.card (lin (∑ i ∈ S, unitX i (x i))) := by
  induction S using Finset.induction_on with
  | empty =>
    have h : lin (ι:=ι) (0 : ι → ℤ) = 1 := rfl
    rw [sum_empty,h]
    exact empty
  | @insert i S h ih =>
    rw [sum_insert h,← lin_add,card_insert_of_notMem h,add_comm]
    exact join (single (some i) (hw _ (mem_insert_self ..)))
      (ih fun j hj => hw j (mem_insert_of_mem hj))

def length (ι : Type) [Fintype ι] :=
  Fintype.card (Finset ι) * cost (Fintype.card ι) + Fintype.card ι

theorem reach [Fintype ι] (hL : 0 < L) (g : G ι ℤ)
    (hx : ∀ i, (g.x i).natAbs ≤ L)
    (hz : ∀ I, 0 ≤ g.z I ∧ (g.z I).toNat < L^(I.card+1)) :
    Word L (length ι) g := by
  have tx := all_lin g.x univ (fun j _ => hx j)
  have tz := all_tr g.z univ (n:=cost (Fintype.card ι)) (L:=L) (by
    intro I _
    have hw := digit hL I (g.z I).toNat (hz I).2
    rw [Int.toNat_of_nonneg (hz I).1] at hw
    exact enlarge hw (cost_mono (card_le_univ _)))
  rw [show (∑ i, unitX i (g.x i)) = g.x by
    funext i
    simp [sum_point,unitX]] at tx
  rw [show (∑ I, unit I (g.z I)) = g.z by
    funext I
    simp [sum_point,unit]] at tz
  simpa [length,tr_lin] using join tz tx

theorem steps (hw : Word L n g) : ∃ F : ℕ → G ι ℤ, F 0 = 1 ∧ F n = g ∧
    ∀ k, ∃ (i : Option ι) (t : ℤ), t.natAbs ≤ L ∧ F (k+1) = F k * move i t := by
  obtain ⟨l,hl,hb,rfl⟩ := hw
  refine ⟨fun k => ((l.map act).take k).prod,by simp,?_,?_⟩
  · dsimp only
    rw [List.take_of_length_le (by simpa)]
  intro k
  by_cases h : k < l.length
  · refine ⟨l[k].1,l[k].2,hb _ (List.getElem_mem _),?_⟩
    simp [List.prod_take_succ _ _ (by simpa : k < (l.map act).length), act]
  · refine ⟨none,0,by simp,?_⟩
    have he : (l.map act).length ≤ k := by simpa using le_of_not_gt h
    dsimp only
    rw [List.take_of_length_le he,List.take_of_length_le (he.trans (Nat.le_succ k))]
    simp

end
end SubsetWords
