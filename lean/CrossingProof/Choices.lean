import CrossingProof.AssembleParts
import CrossingProof.ContractWindows
import CrossingProof.WholeWiring
import CrossingProof.WholeCopies

/- Chapter 8. §8.4. Include the description and alternative index in vertex names. Output and input expansions have equivalent balance and identical terminal observations, for arbitrary multisets of choices. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Classical
namespace SumProductProof.Grammar.CutDeck

open Function Window
variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
variable {L : CutDeck b D rate cap}

structure Alt (d : L.Desc) where
  W : Window b d.k
  subs : d.W.Subs W
  bit : W.V → Bool
  obs : observations W.terminal bit (Multiset.tab id) = L.obs d.rows
  heat : W.V → ℕ
  rule : W.V → LocalRule
  cheap : ∀ v s, |(rule v).wt s| ≤ 1
  e : ℤ

namespace Alt
variable {d : L.Desc} (a : Alt d)
def size := Nat.card a.W.V
def mass (q : ℕ) := (Multiset.tab fun v => q ^ a.heat v).sum
def value : (Fin d.k → Socket ℕ) → ℤ := a.W.part a.rule
end Alt

structure Catalog (L : CutDeck b D rate cap) (E : Type) where
  count : L.Desc → ℕ
  alt : (d : L.Desc) → Fin (count d) → Alt d
  charge : (d : L.Desc) → Fin (count d) → (E → ℤ)

namespace Catalog
variable {E : Type} (C : L.Catalog E)

abbrev J (d : L.Desc) := Fin (C.count d)
abbrev Tag := (d : L.Desc) × C.J d
abbrev win (t : C.Tag) : Window b t.1.k := (C.alt t.1 t.2).W
abbrev edge (t : C.Tag) := t.1.edge
abbrev R := Vert C.win
def bit (r : C.R) := (C.alt r.1.1 r.1.2).bit r.2
def terminal (r : C.R) := (C.win r.1).terminal r.2
abbrev sock := Zipper.sock C.win C.edge

def before (p : Multiset C.Tag) := flat (p.map Sigma.fst)
def after (p : Multiset C.Tag) := p.bind (Zipper.rows C.win)
abbrev pack := Zipper.pack C.win

lemma bal_after (p : Multiset C.Tag) : Bal C.sock (C.after p) ↔ Bal L.sock (C.before p) := by
  obtain ⟨I,_,f,rfl⟩ := Multiset.exists_tab p
  rw [before,Multiset.map_tab,bal_flat,after,sock,Zipper.balanced]

lemma obs_after (p : Multiset C.Tag) :
    observations C.terminal C.bit (C.after p) = L.obs (C.before p) := by
  rw [before,flat,Knit.obs,observations_bind,Multiset.bind_map,after,observations_bind]
  apply congrArg (Multiset.bind p)
  funext t
  rw [Zipper.rows,observations_tab]
  exact (C.alt t.1 t.2).obs

lemma pack_after (p : Multiset C.Tag) : C.pack (C.after p) = p := Zipper.pack_flat ..
lemma after_pack {m : Multiset C.R} (h : Bal C.sock m) : C.after (C.pack m) = m :=
  Zipper.flat_pack _ _ h

lemma old_nonempty {p : Multiset C.Tag} (h : C.after p ≠ 0) : C.before p ≠ 0 := by
  obtain ⟨r,m⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨t,a,_⟩ := Multiset.mem_bind.mp m
  obtain ⟨v,b⟩ := Multiset.card_pos_iff_exists_mem.mp t.1.size_pos
  have hv : v ∈ C.before p :=
    Multiset.mem_bind.mpr ⟨t.1,Multiset.mem_map.mpr ⟨t,a,rfl⟩,b⟩
  intro e
  simp [e] at hv
end Catalog

end SumProductProof.Grammar.CutDeck

end

