import CrossingProof.Rearrange
import CrossingProof.BalancedPairs
import CrossingProof.Neighbors

/- Chapter 8. §8.4. Two ordered ends encode the sign of a port. Exchanging them reverses the sign, and a diagonal pair stands for a closed free port. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

abbrev Socket (K : Type*) := K × K
variable {K K' X : Type*} {V W : Type}

def InBal (u : Multiset (Socket K)) := u.map Prod.swap = u
def sockets (sock : X → Port → Socket K) (m : Multiset X) :=
  m.bind fun a => Multiset.tab (sock a)
def Bal (sock : X → Port → Socket K) (m : Multiset X) := InBal (sockets sock m)
abbrev onPorts (sock : X → Port → K) (f : V → X) (d : Dart V) := sock (f d.1) d.2
def Map.Match (G : Map V) (s : Dart V → Socket K) := ∀ d, s (G.flip d) = (s d).swap

@[simp] lemma inBal_zero : InBal (0 : Multiset (Socket K)) := rfl
lemma InBal.add {u v : Multiset (Socket K)} (h : InBal u) (a : InBal v) : InBal (u+v) := by
  rw [InBal,Multiset.map_add,h,a]

lemma inBal_count [DecidableEq K] {u : Multiset (Socket K)} :
    InBal u ↔ ∀ k, u.count k.swap = u.count k := by
  rw [InBal,Multiset.ext]
  have e (k : Socket K) : (u.map Prod.swap).count k = u.count k.swap := by
    simpa using Multiset.count_map_eq_count' Prod.swap u Prod.swap_injective k.swap
  simp only [e]

lemma inBal_map {u : Multiset (Socket K)} (f : Socket K → Socket K')
    (h : ∀ k, f k.swap = (f k).swap) (inj : Function.Injective f) :
    InBal (u.map f) ↔ InBal u := by
  have e : Prod.swap ∘ f = f ∘ Prod.swap := funext fun k => (h k).symm
  rw [InBal,Multiset.map_map,e,← Multiset.map_map]
  exact (Multiset.map_injective inj).eq_iff
lemma InBal.map {u : Multiset (Socket K)} (a : InBal u) (f : Socket K → Socket K')
    (h : ∀ k, f k.swap = (f k).swap) : InBal (u.map f) := by
  rw [InBal,Multiset.map_map,show Prod.swap ∘ f = f ∘ Prod.swap from funext fun k =>
    (h k).symm,← Multiset.map_map,a]

lemma InBal.filter {u : Multiset (Socket K)} (a : InBal u)
    (p : Socket K → Prop) [DecidablePred p] (h : ∀ k, p k.swap ↔ p k) :
    InBal (u.filter p) := by
  rw [InBal]
  conv_rhs => rw [← show u.map Prod.swap = u from a,Multiset.filter_map]
  exact congrArg _ (Multiset.filter_congr (p:=p) (q:=p ∘ Prod.swap) fun k _ => (h k).symm)

lemma inBal_tab {I : Type*} [Finite I] (p : I → Socket K) :
    InBal (Multiset.tab p) ↔ ∃ f : I → I, Function.Involutive f ∧ ∀ i, p (f i) = (p i).swap := by
  rw [InBal,Multiset.map_tab]
  refine ⟨fun h => Multiset.tab_involutive Prod.swap_swap h.symm,?_⟩
  rintro ⟨f,h,e⟩
  exact Multiset.tab_eq_iff.mpr ⟨h.toPerm,fun i => (e i).symm⟩

lemma sockets_tab [Finite V] (sock : X → Port → Socket K) (f : V → X) :
    sockets sock (Multiset.tab f) = Multiset.tab (onPorts sock f) := by
  rw [sockets,Multiset.bind,Multiset.map_tab,Multiset.tab_prod (onPorts sock f)]
  rfl

lemma bal_tab [Finite V] {sock : X → Port → Socket K} {f : V → X} :
    Bal sock (Multiset.tab f) ↔ ∃ G : Map V, G.Match (onPorts sock f) := by
  rw [Bal,sockets_tab,inBal_tab]
  exact ⟨fun ⟨g,h,e⟩ => ⟨⟨g,h⟩,e⟩,fun ⟨G,e⟩ => ⟨_,G.involutive,e⟩⟩

end SumProductProof

end

