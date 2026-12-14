import CrossingProof.RecordSystem

/- Chapter 8. §8.4. Every nonempty balanced collection contains a root. If it has at most one, it determines all the terminal bits uniquely. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof.Knit

variable {b : ℕ} {D : Type} {V : Type} [Finite V]

variable {L : Knit b D} {m : Multiset L.R}

lemma roots_eq_of_panel {f : V → L.R} {G : Map V} (p : G.Panel (L.terminal ∘ f)) :
    L.roots (Multiset.tab f) = 1 := by
  rw [roots,Multiset.map_tab,Multiset.count_tab,Nat.card_eq_one_iff_unique]
  obtain ⟨v,hv,u⟩ := p.each ⟨0,L.pos⟩
  exact ⟨⟨fun a b => Subtype.ext ((u a a.2).trans (u b b.2).symm)⟩,⟨⟨v,hv⟩⟩⟩

lemma existsUnique_valid (h : Bal L.sock m) (a : L.roots m ≤ 1) (ne : m ≠ 0) :
    ∃! x, L.Valid x m := by
  obtain ⟨I,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨G,hg⟩ := bal_tab.mp h
  have big : Nonempty I := by
    rw [Ne,← Multiset.card_eq_zero,Multiset.card_tab] at ne
    exact (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero ne)).1
  have p := (L.sound big G f hg a).2
  refine ⟨fun i => L.bit (f (p.root i)),⟨h,roots_eq_of_panel p,exposes_tab.mpr ?_⟩,?_⟩
  · intro v i e
    rw [p.eq_root (v:=v) e]
  intro x hx
  exact funext fun i => (exposes_tab.mp hx.exposes _ i (p.terminal_root i)).symm

lemma roots_pos (h : Bal L.sock m) (ne : m ≠ 0) : 0 < L.roots m := by
  by_contra! no
  obtain ⟨_,c,_⟩ := existsUnique_valid (L:=L) h (by omega) ne
  exact no.not_gt (Nat.one_pos.trans_eq c.roots.symm)

def mass (L : Knit b D) (q : ℕ) (m : Multiset L.R) := (m.map (fun r => q^L.heat r)).sum
lemma card_le_mass {q} (hq : 0 < q) (m : Multiset L.R) : m.card ≤ L.mass q m := by
  induction m using Multiset.induction_on with
  | empty => simp [mass]
  | cons x m ih =>
    rw [Multiset.card_cons,mass,Multiset.map_cons,Multiset.sum_cons,add_comm]
    exact Nat.add_le_add (Nat.pow_pos hq) ih

end SumProductProof.Knit

end

