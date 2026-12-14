import CrossingProof.Preorder
import CrossingProof.LocalChecks

/- Chapter 8. §8.3. Encode the distance, parent port, subtree total and one propagated number. A single set of equations supports names and sums. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator.Parent

variable {V : Type} {M : ℕ} {G : Map V} {root : V → Bool} {p : V → Label M}

abbrev Row (M t u : ℕ) := Label M × Fin (t+1) × Fin u

lemma row_card (M t u X : ℕ) (hx : 2 ≤ X) (hm : M ≤ X)
    (ht : t+1 ≤ X^2) (hu : u ≤ X^2) : Nat.card (Row M t u) ≤ X^10 := by
  simp only [Row,Label,Port,Nat.card_prod,Nat.card_fin]
  have a : 4 ≤ X^2 := Nat.pow_le_pow_left hx 2
  calc
    _ ≤ X * X^2 * (X^2 * X^2) := Nat.mul_le_mul (Nat.mul_le_mul hm a) (Nat.mul_le_mul ht hu)
    _ = X^7 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

variable {t u : ℕ} {w : V → ℕ}

def read (e : Env (Row M t u)) (i : Port) :=
  if sends (e.nbr i).1.1 (e.nbr i).2 then (e.nbr i).1.2.1.val else 0

def Check (e : Env (Row M t u)) (r : Bool) (v : ℕ) :=
  Test (e.map Prod.fst) r ∧ e.self.2.1.val = v + ∑ i, read e i

def CountCheck (e : Env (Row M t u)) (r : Bool) (v : ℕ) :=
  Check e r v ∧ (r = true → e.self.2.2.val = e.self.2.1.val) ∧ ∀ i, e.self.2.2 = (e.nbr i).1.2.2

def NameCheck (e : Env (Row M t u)) (r : Bool) :=
  Check e r 1 ∧ (r = true → e.self.2.2.val = 0) ∧
  ∀ i, sends (e.nbr i).1.1 (e.nbr i).2 →
    (e.nbr i).1.2.2.val = e.self.2.2.val + (1+∑ j, if j < i then read e j else 0)

lemma checked (c : V → Row M t u) (h : ∀ v, Check (G.env c v) (root v) (w v)) :
    Valid G root (fun v => (c v).1) ∧
    Totals G (fun v => (c v).1) w (fun v => (c v).2.1.val) :=
  ⟨fun v => (h v).1,fun v => (h v).2⟩

lemma checkedPrefix (c : V → Row M t u) (h : ∀ v, NameCheck (G.env c v) (root v)) :
    Prefix G root (fun v => (c v).1) (fun v => (c v).2.1.val) (fun v => (c v).2.2.val) :=
  fun v => (h v).2

lemma count [Fintype V] (c : V → Row M t u) (hr : ∃! v, root v = true)
    (h : ∀ v, CountCheck (G.env c v) (root v) (w v)) (v : V) :
    (c v).2.2.val = ∑ z, w z := by
  obtain ⟨a,b⟩ := checked (w:=w) c (fun v => (h v).1)
  obtain ⟨r,e⟩ := hr.exists
  have same := (a.preconn hr v r).const (fun x => (c x).2.2) (fun d => (h d.1).2.2 d.2)
  exact (congrArg Fin.val same).trans (((h r).2.1 e).trans (b.root_val a hr r e))

end SumProductProof.Separator.Parent

end

