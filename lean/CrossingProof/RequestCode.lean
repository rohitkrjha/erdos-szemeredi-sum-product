import CrossingProof.ReadRequests
import CrossingProof.LookupBits
import CrossingProof.RawFields

/- Chapter 8. §8.5. Address the memory by a zero-padded request word. The memory is zero at every unused address. All records must consult that one memory. -/
set_option autoImplicit false
set_option maxHeartbeats 1620000
noncomputable section
open Classical
namespace SumProductProof.CircuitBook

variable {I J σ τ : Type} {k q w : ℕ}

open Codec
variable [Finite I]

abbrev linkCode (I : Type) [Finite I] (k : ℕ) : Codec (Link I k) := tiny _
abbrev pinCode (I : Type) [Finite I] (k q : ℕ) : Codec (Pins I k q) := pi fun _ => linkCode I k
abbrev scriptCode (I : Type) [Finite I] (k q : ℕ) : Codec (Script I k q) :=
  (pi fun _ => pinCode I k q).prod (word _)
abbrev reqCode (I : Type) [Finite I] (k q : ℕ) : Codec (Request I k q) :=
  (fin _).prod ((pinCode I k q).prod ((word _).prod bool))

lemma link_card : Nat.card (Link I k) = Nat.card I + (k+2) := by
  simp [Link,Nat.card_sum]

lemma link_len : (linkCode I k).len = Nat.clog 2 (Nat.card I + (k+2)) := by
  rw [linkCode,len_tiny,link_card]

lemma req_len : (reqCode I k q).len =
    Nat.clog 2 (k+1) + (q*(linkCode I k).len + (q+1)) := by
  simp [reqCode,pinCode,len_pi,len_prod]

variable {c : Codec σ} {n : ℕ}
def address (h : (reqCode c.idx k q).len ≤ n) (x : σ) (s : Script c.idx k q)
    (i : Fin (k+1)) : Fin n → Bool :=
  (reqCode c.idx k q).patch (intoFin _ h) (request (c.val x) s i)

lemma permissions (h : (reqCode c.idx k q).len ≤ n) {R : σ → Prop} (wq : max 4 w ≤ q)
    (test : Test w c.src k R) :
    ∃ (memory : (Fin n → Bool) → Bool) (plan : σ → Script c.idx k q),
      ∀ x s, (∀ i, memory (address h x s i) = true) ↔ R x ∧ plan x = s := by
  obtain ⟨ok,v,u⟩ := trace wq test
  let enc := (reqCode c.idx k q).patch (intoFin _ h)
  have hi : Function.Injective enc := patch_injective _
  let mem := Function.extend enc (fun a => decide (ok a)) (fun _ => false)
  have r (a) : mem (enc a) = decide (ok a) := hi.extend_apply ..
  refine ⟨mem,v,fun x s => ?_⟩
  change (∀ i, mem (enc (request (c.val x) s i)) = true) ↔ _
  simp only [r,decide_eq_true_eq,u]

variable {T : Signals τ} {l : ℕ} {x : τ → σ} {v : τ → Script c.idx k q}
lemma easy_address (h : (reqCode c.idx k q).len ≤ n)
    (x0 : c.Easy w T l x) (v0 : (scriptCode c.idx k q).Easy w T l v) (i : Fin (k+1)) :
    (word _).Easy w T (Nat.card (Link c.idx k)*((linkCode c.idx k).len*(l+2)+l+2)+l)
      (fun t => address h (x t) (v t) i) := by
  let b (j : Link c.idx k) (t : τ) := fetch (c.val (x t)) (fun u : Fin k => (v t).2 u.succ) j
  have gate (j) : Bit w T l (b j) := by
    rcases j with j|(j|j)
    · exact x0 j
    · exact v0.snd j.succ
    · exact .const j
  have m : l ≤ Nat.card (Link c.idx k)*((linkCode c.idx k).len*(l+2)+l+2)+l :=
    Nat.le_add_left ..
  apply Easy.patch
  apply easy_prod_iff.mpr
  refine ⟨.const i, easy_prod_iff.mpr ⟨(v0.fst.apply i).mono m,
    easy_prod_iff.mpr ⟨?_, easy_bool_iff.mpr ((v0.snd i).mono m)⟩⟩⟩
  intro j
  change Fin q at j
  exact (Bit.lookup ((v0.fst.apply i).apply j) gate).mono (Nat.le_add_right ..)

end SumProductProof.CircuitBook

end

