import CrossingProof.PortCounts
import CrossingProof.Weights

/- Chapter 8. §8.4. Give every vertex its own name in the initial panel. Balance propagates equal multiplicities through every edge, forcing exactly one copy. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Init

open Function
variable {b n w u K Z : ℕ} (S : Slab b)

def socket (v : S.V) (i : Port) : Socket (Dart S.V) := ((v,i),S.G.flip (v,i))
lemma socket_match : S.G.Match (onPorts (socket S) id) := by intro d; simp [socket,onPorts]
lemma socket_inj : Injective (onPorts (socket S) id) := fun _ _ e => congrArg Prod.fst e

lemma uniform [DecidableEq S.V] {m : Multiset S.V} (h : Bal (socket S) m) (v w : S.V) :
    m.count v = m.count w := by
  have unique {a : S.V} {p : Port} (b q) (e : socket S b q = socket S a p) :
      b = a ∧ q = p := Prod.mk.inj (congrArg Prod.fst e)
  exact (S.panel.preconn v w).const (m.count ·)
    fun d => h.count_eq unique unique (socket_match S d)

lemma canonical (r : Fin b) {m : Multiset S.V} (ne : m ≠ 0) (h : Bal (socket S) m)
    (hr : (m.map S.terminal).count (some r) ≤ 1) : m = Multiset.tab id := by
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero ne
  let v := S.panel.root r
  have e : S.terminal v = some r := S.panel.terminal_root r
  have upper : m.count v ≤ 1 := by
    rw [Multiset.count_map] at hr
    simpa [Multiset.count_filter,e] using (Multiset.count_le_card v _).trans hr
  apply Multiset.ext.mpr
  intro u
  have force : m.count u = 1 := le_antisymm
    ((uniform S h u v).le.trans upper) ((Multiset.count_pos.mpr ha).trans_eq (uniform S h a u))
  rw [force,Multiset.count_tab]
  simp

abbrev R := (v : S.V) × (S.rule v).state
def sock (r : R S) (i : Port) := Socket.pair (socket S r.1 i) ((S.rule r.1).msg r.2 i)

lemma canonical_of {V : Type} [Finite V] (ne : Nonempty V) (r : Fin b) {G : Map V} {f : V → R S}
    (h : G.Match (onPorts (sock S) f))
    (hr : ((Multiset.tab f).map (fun a => S.terminal a.1)).count (some r) ≤ 1) :
    (Multiset.tab f).map Sigma.fst = Multiset.tab id := by
  rw [Multiset.map_tab]
  apply canonical S r
  · rw [Ne,← Multiset.card_eq_zero,Multiset.card_tab]
    exact Nat.card_pos.ne'
  · exact bal_tab.mpr ⟨G,fun d => (Socket.pair_swap.mp (h d)).1⟩
  · simpa using hr

variable (hb : 0 < b) (hs : S.Small n u)
def kit : Kit b Unit where
  R := R S
  terminal r := S.terminal r.1
  bit r := S.bit r.1 r.2
  K := Dart S.V × ℕ
  sock := sock S
  pos := hb
  charge _ := 0
  heat _ := 0
  wt r := (S.rule r.1).wt r.2
  cheap r := (hs.small r.1).wt r.2
  sound {V} _ ne G f h hr := by
    have perm := canonical_of S ne ⟨0,hb⟩ h hr
    rw [Multiset.map_tab] at perm
    have a : G.Match (onPorts (socket S) fun v => (f v).1) :=
      fun d => (Socket.pair_swap.mp (h d)).1
    obtain ⟨i,p⟩ := (socket_match S).transfer a perm.symm (terminal:=S.terminal) (socket_inj S) S.panel
    exact ⟨fun _ _ z => i (congrArg (fun q : Socket (Dart S.V × ℕ) => (q.1.1,q.2.1)) z),p⟩

end SumProductProof.Grammar.Init

end

