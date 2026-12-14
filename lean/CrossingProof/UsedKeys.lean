import CrossingProof.RootSupport
import CrossingProof.DartSupport

/- Chapter 8. §8.6. Every nonempty group costs one unit plus the number of fixed tests, its input support and its outward port support. Connectedness pays for the nonempty groups. -/
set_option autoImplicit false
set_option maxHeartbeats 1660000
noncomputable section
open Classical
namespace SumProductProof.First.Annotation

variable {s : Scale} {B : Library s} {x : s.Input} {M R K : ℕ}
  (P : Annotation B M R K) 

def presence (S : Soup s) (g : Multiset S.Row) := if g = 0 then 0 else 1

lemma membership (S : Soup s) (k) (m : Multiset S.Row) (r) (h : r ∈ S.group m k) :
    r ∈ m ∧ S.key r = k := Multiset.mem_filter.mp h

variable {V : Type} [Finite V] (f : V → P.Row)

def active (k : Fin M) := if k ∈ Set.range (P.key ∘ f) then 1 + Nat.card B.D else 0

lemma key_cost (i : Fin M) :
    let g := P.soup.group (Multiset.tab f) i
    (presence P.soup g + supportSize (P.soup.charges g)) ≤
      P.active f i + (P.rootLoad g + P.outgoing g) := by
  intro g
  by_cases z : g = 0
  · simp [z,Soup.charges,presence]
  have e : i ∈ Set.range (P.key ∘ f) := by
    obtain ⟨r,hr⟩ := Multiset.exists_mem_of_ne_zero z
    obtain ⟨a,b⟩ := membership P.soup i _ r hr
    obtain ⟨v,rfl⟩ := Multiset.mem_tab.mp a
    exact ⟨v,b⟩
  rw [active,ite_eq_left e,presence,ite_eq_right z]
  exact (Nat.add_le_add_left (P.row_support g) 1).trans_eq (by ac_rfl)

lemma nactive (G : Map V) (h : G.Preconn) :
    ∑ i, P.active f i ≤ (G.cross (P.key ∘ f)+1) * (1 + Nat.card B.D) := by
  apply le_trans _ (Nat.mul_le_mul_right _ (G.card_range_le_cross_add_one h (P.key ∘ f)))
  unfold active
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.card_eq_fintype_card
    (α:=Set.range (P.key ∘ f)),Fintype.card_subtype]

lemma sparse_count (G : Map V) (h : G.Preconn) (ok : G.Match (onPorts P.wire f))
    (h' : P.Sound x (Multiset.tab f)) :
    P.soup.sparsity (Multiset.tab f) ≤
      (G.cross (P.key ∘ f)+1) * (1 + Nat.card B.D) + (s.N*2 + G.cross (P.key ∘ f)*2) := by
  rw [Soup.sparsity,finsum_eq_sum_of_fintype]
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => P.key_cost f i)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  exact Nat.add_le_add (P.nactive f G h)
    (Nat.add_le_add (P.root_budget _ h') (total_ports G P.wire P.key f ok))

end SumProductProof.First.Annotation

end

