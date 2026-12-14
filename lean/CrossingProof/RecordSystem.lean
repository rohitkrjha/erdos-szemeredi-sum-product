import CrossingProof.Sockets
import CrossingProof.Panel

/- Chapter 8. §8.4. An assembly is a multiset of records. Soundness applies to every nonempty realization with at most one root, including the case where no root was assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

structure Knit (b : ℕ) (D : Type) where
  R : Type
  [finite : Finite R]
  terminal : R → Option (Fin b)
  bit : R → Bool
  K : Type
  sock : R → Port → Socket K
  pos : 0 < b
  sound {V : Type} [Finite V] (hne : Nonempty V) (G : Map V) (f : V → R)
      (h : G.Match (onPorts sock f))
      (hr : ((Multiset.tab f).map terminal).count (some ⟨0,pos⟩) ≤ 1) :
    Function.Injective (onPorts sock f) ∧ G.Panel (terminal ∘ f)
  charge : R → D → ℤ
  heat : R → ℕ
attribute [instance] Knit.finite

namespace Knit
variable {b : ℕ} {D : Type} {V : Type} [Finite V]

variable (L : Knit b D)
def roots (m : Multiset L.R) := (m.map L.terminal).count (some ⟨0,L.pos⟩)
def Exposes (x : Fin b → Bool) (m : Multiset L.R) :=
  ∀ r ∈ m, ∀ i, L.terminal r = some i → L.bit r = x i
def cost (m : Multiset L.R) : D → ℤ := (m.map L.charge).sum

structure Valid (x : Fin b → Bool) (m : Multiset L.R) : Prop where
  bal : Bal L.sock m
  roots : L.roots m = 1
  exposes : L.Exposes x m

@[ext] structure Cfg (x : Fin b → Bool) where
  rows : Multiset L.R
  valid : L.Valid x rows

variable {L} {x : Fin b → Bool} {m : Multiset L.R} {f : V → L.R}
@[simp] lemma exposes_tab :
    L.Exposes x (Multiset.tab f) ↔ ∀ v i, L.terminal (f v) = some i → L.bit (f v) = x i := by
  simp [Exposes]

lemma Valid.nonempty (h : L.Valid x m) (e : Multiset.tab f = m) : Nonempty V := by
  have g := h.roots
  rw [Knit.roots,← e, Multiset.map_tab, Multiset.count_tab] at g
  obtain ⟨⟨v,_⟩⟩ := (Nat.card_pos_iff.mp (Nat.one_pos.trans_eq g.symm)).1
  exact ⟨v⟩

lemma Valid.sound (h : L.Valid x m) (e : Multiset.tab f = m)
    {G : Map V} (g : G.Match (onPorts L.sock f)) :
    Function.Injective (onPorts L.sock f) ∧ G.Panel (L.terminal ∘ f) := by
  subst m
  exact L.sound (h.nonempty rfl) G f g h.roots.le
lemma Valid.exists_match (h : L.Valid x m) (e : Multiset.tab f = m) :
    ∃ G : Map V, G.Match (onPorts L.sock f) := by
  subst m
  exact bal_tab.mp h.bal
lemma Valid.sock_inj (h : L.Valid x m) (e : Multiset.tab f = m) :
    Function.Injective (onPorts L.sock f) := by
  obtain ⟨_,g⟩ := h.exists_match e
  exact (h.sound e g).1
lemma Valid.inj (h : L.Valid x m) (e : Multiset.tab f = m) : Function.Injective f := by
  intro v w eq
  have a : ((v,0) : Dart V) = (w,0) := h.sock_inj e (by simp [onPorts,eq])
  exact congrArg Prod.fst a
lemma Valid.nodup (h : L.Valid x m) : m.Nodup := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  exact Multiset.nodup_tab.mpr (h.inj rfl)
instance : Fintype (L.Cfg x) := by
  let _ := Fintype.ofFinite L.R
  let f : L.Cfg x → Finset L.R := fun c => ⟨c.rows,c.valid.nodup⟩
  have : Finite (L.Cfg x) := Finite.of_injective f fun _ _ h => Cfg.ext (congrArg Finset.val h)
  exact Fintype.ofFinite _
end Knit

end SumProductProof

end

