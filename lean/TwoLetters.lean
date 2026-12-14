import IntegerBook

/- The integer binomial expansion, with both price and Euclidean estimates
on a word in two letters. Positions are distinguishable. -/
set_option autoImplicit false
set_option maxHeartbeats 770000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X : Type} [Finite X] {n : ℕ} {r t : ℝ}

def coordinate (x y : X → ℤ) (i : Bool) := if i then y else x
def counts (u : Fin n → Bool) : ℕ := ∑ i, if u i then 1 else 0

def strand (x y : X → ℤ) (u : Fin n → Bool) (z : Fin n → X) : ℤ :=
  ∏ i, coordinate x y (u i) (z i)

def charge (u : Fin n → Bool) (r t : ℝ) := n * r + counts u * (t-r)

lemma counts_le (u : Fin n → Bool) : counts u ≤ n := by
  unfold counts
  simpa using (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ => 1)
    (fun i _ => show (if u i then 1 else 0) ≤ 1 by split <;> simp))

lemma charge_start (u : Fin (n+1) → Bool) (r t : ℝ) :
    charge u r t = (if u 0 then t else r) + charge (fun i : Fin n => u i.succ) r t := by
  have he : counts u = (if u 0 then 1 else 0) + counts (fun i : Fin n => u i.succ) := by
    simp only [counts,Fin.sum_univ_succ]
  rw [charge,he,charge]
  cases h : u 0 <;> simp <;> ring

omit [Finite X] in
lemma strand_sum (x y : X → ℤ) (n : ℕ) :
    tpow (x+y) n = ∑ u : Fin n → Bool, strand x y u := by
  funext z
  have e := Fintype.prod_sum (κ:=fun _ : Fin n => Bool) (fun i b => coordinate x y b (z i))
  simpa only [Fintype.sum_bool,coordinate,Bool.false_eq_true,ite_false,ite_true,add_comm,
    tpow_apply,Pi.add_apply,Finset.sum_apply,strand] using e

def peel (n : ℕ) (X : Type) : (Fin (n+1) → X) ≃ X × (Fin n → X) :=
  (Fin.consEquiv (fun _ : Fin (n+1) => X)).symm

omit [Finite X] in
lemma peel_rel (B : Board S X) (s : S) (x y : Fin (n+1) → X) :
    (B.pow (n+1)).rel s x y ↔ (B.prod (B.pow n)).rel s (peel n X x) (peel n X y) := by
  exact ⟨fun h => ⟨h 0,fun i => h i.succ⟩,
    fun h i => Fin.cases h.1 (fun j => h.2 j) i⟩

omit [Finite X] in
lemma strand_start (x y : X → ℤ) (u : Fin (n+1) → Bool) :
    strand x y u = tmul (coordinate x y (u 0))
      (strand x y (fun i : Fin n => u i.succ)) ∘ peel n X := by
  funext z
  rw [strand,Fin.prod_univ_succ]
  rfl

variable {x y : X → ℤ} {B : Board S X}

lemma word_arch (hx : Arch x r) (hy : Arch y t) (u : Fin n → Bool) :
    Arch (strand x y u) (charge u r t) := by
  induction n with
  | zero =>
    let _ := Fintype.ofFinite X
    simp [Arch,weight_eq,strand,charge,counts]
  | succ n ih =>
    let _ := Fintype.ofFinite X
    have ha : Arch (coordinate x y (u 0)) (if u 0 then t else r) := by
      cases e : u 0 <;> simp only [coordinate,Bool.false_eq_true,ite_false,ite_true] <;> assumption
    have hb := ha.tmul (ih fun i => u i.succ)
    rw [Arch,weight_eq] at hb
    rw [Arch,charge_start,strand_start,weight_eq]
    exact (Equiv.sum_comp (peel n X) (fun z =>
      ((tmul (coordinate x y (u 0)) (strand x y (fun i : Fin n => u i.succ)) z : ℤ):ℝ)^2)).le.trans hb

namespace Book

variable (H : Book S)

lemma by_letter (u : Fin n → Bool) (hx : H.val B x ≤ ↑r) (hy : H.val B y ≤ ↑t) :
    H.val (B.pow n) (strand x y u) ≤ ↑(charge u r t) := by
  induction n with
  | zero =>
    rw [show strand x y u = 1 by ext; simp [strand],H.single]
    simp [charge,counts]
  | succ n ih =>
    have ha : H.val B (coordinate x y (u 0)) ≤ ↑(if u 0 then t else r) := by
      cases e : u 0 <;> simp only [coordinate,Bool.false_eq_true,ite_false,ite_true] <;> assumption
    rw [charge_start,strand_start]
    refine le_trans ?_ (H.product ha (ih fun i => u i.succ))
    exact (H.val_eq (e:=peel n X) (fun s => peel_rel B s) (fun _ => rfl)).le

lemma power (B : Board S X) (x : X → ℤ) (n : ℕ) :
    H.val (B.pow n) (tpow x n) = n • H.val B x := by
  induction n with
  | zero => rw [show tpow x 0 = 1 by ext; simp,H.single,zero_smul]
  | succ n ih =>
    have eq (u : Fin (n+1) → X) :
        tpow x (n+1) u = tmul x (tpow x n) (peel n X u) := by rw [tpow,Fin.prod_univ_succ]; rfl
    rw [H.val_eq (e:=peel n X) (fun s => peel_rel B s) eq,H.pair,ih,succ_nsmul,add_comm]

lemma power_le {a : ℝ} (h : H.val B x ≤ ↑a) (n : ℕ) :
    H.val (B.pow n) (tpow x n) ≤ ↑(n * a) := by
  rw [H.power,← nsmul_eq_mul,WithBot.coe_nsmul]
  exact nsmul_le_nsmul_right h n

end Book

end
end Ledger
