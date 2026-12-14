import CrossingProof.BooleanGates

/- Chapter 8. §8.3. Predicate connectives and bounded quantification, charging a gate for each join. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

namespace Test
variable {P Q R : σ → Prop}

lemma map (h : Test w S k P) (f : Prop → Prop) : Test w S (k+1) (fun x => f (P x)) :=
  (h.bit.map (fun t => decide (f (t = true)))).test.congr (by simp)
lemma map₂ (h : Test w S k P) (g : Test w S l Q) (f : Prop → Prop → Prop) :
    Test w S (k+l+1) (fun x => f (P x) (Q x)) :=
  (h.bit.map₂ g.bit (fun t u => decide (f (t = true) (u = true)))).test.congr (by simp)
lemma not (h : Test w S k P) : Test w S (k+1) (fun x => ¬P x) := h.map Not
lemma and (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun x => P x ∧ Q x) := h.map₂ g (fun a b => a ∧ b)
lemma or (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun x => P x ∨ Q x) := h.map₂ g (fun a b => a ∨ b)
lemma imp (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun x => P x → Q x) := h.map₂ g (fun a b => a → b)
lemma iff (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun x => P x ↔ Q x) := h.map₂ g (fun a b => a ↔ b)

lemma ite [DecidablePred P] (h : Test w S k P) (g : Test w S l Q) (r : Test w S m R) :
    Test w S (k+l+m+1) (fun s => if P s then Q s else R s) := by
  refine (Bit.ite h g.bit r.bit).test.congr ?_
  intro s
  split <;> simp

lemma ball (t : Finset I) {f : I → σ → Prop} (h : ∀ i ∈ t, Test w S k (f i)) :
    Test w S (t.card*(k+1)) (fun s => ∀ i ∈ t, f i s) := by
  induction t using Finset.induction_on with
  | empty => simpa using (Test.const True : Test w S 0 _)
  | @insert i t hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
    have a := h i (Finset.mem_insert_self ..)
    have b := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simpa using (a.and b).mono (show k+t.card*(k+1)+1 ≤ t.card*(k+1)+(k+1) by omega)
lemma all [Finite I] {f : I → σ → Prop} (h : ∀ i, Test w S k (f i)) :
    Test w S (Nat.card I*(k+1)) (fun s => ∀ i, f i s) := by
  let _ := Fintype.ofFinite I
  simpa [Nat.card_eq_fintype_card] using ball Finset.univ (fun i _ => h i)

lemma bex (t : Finset I) {f : I → σ → Prop} (h : ∀ i ∈ t, Test w S k (f i)) :
    Test w S (t.card*(k+1)) (fun s => ∃ i ∈ t, f i s) := by
  induction t using Finset.induction_on with
  | empty => simpa using (Test.const False : Test w S 0 _)
  | @insert i t hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
    have a := h i (Finset.mem_insert_self ..)
    have b := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simpa using (a.or b).mono (show k+t.card*(k+1)+1 ≤ t.card*(k+1)+(k+1) by omega)
lemma ex [Finite I] {f : I → σ → Prop} (h : ∀ i, Test w S k (f i)) :
    Test w S (Nat.card I*(k+1)) (fun s => ∃ i, f i s) := by
  let _ := Fintype.ofFinite I
  simpa [Nat.card_eq_fintype_card] using bex Finset.univ (fun i _ => h i)

end Test

end SumProductProof

end

