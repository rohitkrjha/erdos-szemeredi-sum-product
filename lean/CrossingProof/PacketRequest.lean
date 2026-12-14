import CrossingProof.PageRows

/- Chapter 8. §8.7. A header requests position zero when it exists. Each packet meets its own request and asks for its successor only when that index exists. There is no endpoint request. -/
set_option autoImplicit false
set_option maxHeartbeats 1710000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

open Multiset

abbrev Place := B.A.Key × Pos s

def site (k : B.A.Key) (m : Len s) (i : Fin m.val) : B.Place := (k,⟨m,i⟩)
def request (k : B.A.Key) (m : Len s) (n : ℕ) : Multiset B.Place :=
  if h : n < m.val then {B.site k m ⟨n,h⟩} else 0
def start (z : B.Stamp) := B.request z.1 z.2 0
def step (r : B.Place) := B.request r.1 r.2.1 (r.2.2.val+1)
def path (z : B.Stamp) := Multiset.tab (B.site z.1 z.2)

abbrev calls := Slots.total B.start
abbrev asks := Slots.total B.step
abbrev paths := Slots.total B.path

def Chained (h : Multiset B.Stamp) (l : Multiset B.Place) := B.calls h + B.asks l = l

lemma steps (k : B.A.Key) (m : Len s) :
    B.start (k,m) + B.asks (B.path (k,m)) = B.path (k,m) := by
  let f := B.request k m
  have end0 : f m.val = 0 := dite_eq_right (lt_irrefl _)
  have e : f 0 + ∑ i ∈ Finset.range m.val, f (i+1) = ∑ i ∈ Finset.range m.val, f i := by
    rw [add_comm,← Finset.sum_range_succ',Finset.sum_range_succ,end0,add_zero]
  have at_i (i : Fin m.val) : f i.val = {B.site k m i} := dite_eq_left i.isLt
  rw [← Fin.sum_univ_eq_sum_range (fun j => f (j+1)),← Fin.sum_univ_eq_sum_range f] at e
  simp only [at_i] at e
  rw [path,Multiset.tab_eq_sum,map_sum]
  simp only [asks,Slots.total_apply,Multiset.map_singleton,Multiset.sum_singleton]
  exact e

lemma full_chain (h : Multiset B.Stamp) : B.Chained h (B.paths h) := by
  induction h using Multiset.induction_on with
  | empty => simp [Chained]
  | cons a h ih =>
    rw [Chained,← singleton_add, _root_.map_add, _root_.map_add, _root_.map_add,add_add_add_comm]
    exact congrArg₂ (· + ·) (by simpa [paths,calls] using B.steps a.1 a.2) ih

end SumProductProof.Second.Book

end

