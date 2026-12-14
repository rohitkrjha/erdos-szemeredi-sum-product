import CrossingProof.PanelKeys

/- Chapter 8. §8.3. Each dart's successor data are read at the vertex reached via that port, one position clockwise from the return port. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Classical
namespace SumProductProof.PanelChecker

open Function SumProductProof.Map SumProductProof.Map.Euler
variable {M b : ℕ} {V : Type}

abbrev Tags (M b : ℕ) := Port → Runs.Label (8*M) b
abbrev Data (M b : ℕ) := Option (Fin b) × Fin M × Tags M b

def code (d : Dart (Data M b)) := key d.1.2.1 d.1.1 d.2
def nextTag (e : Env (Data M b)) (i : Port) := (e.nbr i).1.2.2 ((e.nbr i).2+1)
def Generate (e : Env (Data M b)) :=
  ∀ i, Runs.Check (code (e.self,i)) (mark e.self.1 i) (e.self.2.2 i) (nextTag e i)

def count (q : Port → Prop) := Nat.card (Subtype q)
lemma count_le (q : Port → Prop) : count q ≤ 4 := by
  simpa [count,Port] using Nat.card_le_card_of_injective _ (Subtype.val_injective (p:=q))
lemma sum_count [Fintype V] (P : Dart V → Prop) :
    ∑ v, count (fun i => P (v,i)) = Nat.card (Subtype P) := by
  simp only [count,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,Fintype.sum_prod_type]

def left (e : Env (Data M b)) :=
  count (fun i => (e.self.2.2 i).1 = code (e.self,i)) + 1
def right (e : Env (Data M b)) :=
  count (fun i => mark e.self.1 i ≠ none ∨ code (e.self,i) < code (e.nbr i))

def Verify [NeZero b] (e : Env (Data M b)) :=
  (e.self.1 ≠ none → code (e.nbr 0) = code (e.self,0)) ∧
  ∀ i j, mark e.self.1 i = some j → (nextTag e i).2.2 = some (j+1)

variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name)
local notation "R" => runs G t name hi

def view (c : V → Tags M b) := G.env (fun x => (t x,name x,c x))
local notation "E" => view G t name

lemma generate_iff (c : V → Tags M b) :
    (∀ v, Generate (E c v)) ↔ c = fun v p => (R).label (v,p) := by
  constructor
  · intro h
    have u := (R).unique (fun d => c d.1 d.2) (fun d => h d.1 d.2)
    exact funext fun v => funext fun i => congrFun u (v,i)
  rintro rfl v i
  exact (R).valid (v,i)

include hi in
lemma gen_unique : ∃! c, ∀ v, Generate (E c v) := by simp [generate_iff G t name hi]

end SumProductProof.PanelChecker

end

