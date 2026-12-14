import CrossingProof.RootBits
import CrossingProof.AssemblyEdges
import CrossingProof.Weights

/- Chapter 8. §8.4. The properties required of each output language. A balanced one-root assembly determines the inputs and the full edge pairing on every indexed presentation. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof.Kit

variable {b : ℕ} {D : Type} (L : Kit b D)

lemma signs (r : L.R) : L.wt r = -1 ∨ L.wt r = 0 ∨ L.wt r = 1 := by
  have h := abs_le.mp (L.cheap r)
  omega
lemma must_root (m : Multiset L.R) (ne : m ≠ 0) (a : Bal L.sock m) : 0 < L.roots m :=
  Knit.roots_pos a ne

theorem assembly {V : Type} [Finite V] (f : V → L.R)
    (a : Bal L.sock (Multiset.tab f)) (r : L.roots (Multiset.tab f) = 1) :
    (∃! x, L.Valid x (Multiset.tab f)) ∧ Function.Injective f ∧
    Function.Injective (onPorts L.sock f) ∧
    (∃! G : Map V, G.Match (onPorts L.sock f) ∧ G.Panel (L.terminal ∘ f)) := by
  have ne : Multiset.tab f ≠ 0 := by
    intro h
    simp [Knit.roots,h] at r
  have u := Knit.existsUnique_valid (L:=L.toKnit) a r.le ne
  obtain ⟨x,v⟩ := u.exists
  obtain ⟨G,h⟩ := v.exists_match rfl
  have i := v.sock_inj rfl
  exact ⟨u,v.inj rfl,i,G,⟨h,(v.sound rfl h).2⟩,fun _ g => g.1.unique h i⟩

end SumProductProof.Kit

end

