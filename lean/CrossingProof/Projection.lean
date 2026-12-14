import CrossingProof.RootBits
import CrossingProof.AssemblyEdges

/- Chapter 8. §8.4. A projection forgets a layer of labels. It preserves all statistics, but a valid projection alone need not have a lift. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof.Knit

variable {b : ℕ} {D : Type}
structure Proj (U L : Knit b D) where
  forget : U.R → L.R
  terminal : ∀ r, L.terminal (forget r) = U.terminal r
  bit : ∀ r, L.bit (forget r) = U.bit r
  charge : ∀ r, L.charge (forget r) = U.charge r
  heat : ∀ r, L.heat (forget r) = U.heat r
  compatible {r s : U.R} {i j : Port} (h : U.sock r i = (U.sock s j).swap) :
    L.sock (forget r) i = (L.sock (forget s) j).swap

namespace Proj
variable {U L : Knit b D} (p : U.Proj L) {V : Type} {x : Fin b → Bool}
lemma matches_of {G : Map V} {f : V → U.R} (h : G.Match (onPorts U.sock f)) :
    G.Match (onPorts L.sock (fun v => p.forget (f v))) := fun d => p.compatible (h d)
lemma bal_of {m : Multiset U.R} (h : Bal U.sock m) : Bal L.sock (m.map p.forget) := by
  obtain ⟨I,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨G,hG⟩ := bal_tab.mp h
  rw [Multiset.map_tab]
  exact bal_tab.mpr ⟨G,p.matches_of hG⟩

@[simp] lemma cost_map (m : Multiset U.R) : L.cost (m.map p.forget) = U.cost m := by
  simp [cost,p.charge]
@[simp] lemma mass_map (q) (m : Multiset U.R) : L.mass q (m.map p.forget) = U.mass q m := by
  simp [mass,p.heat]
@[simp] lemma roots_map (m : Multiset U.R) : L.roots (m.map p.forget) = U.roots m := by
  simp [roots,p.terminal]
@[simp] lemma exposes_map (m : Multiset U.R) : L.Exposes x (m.map p.forget) ↔ U.Exposes x m := by
  simp [Exposes,p.terminal,p.bit]

lemma valid_iff {m : Multiset U.R} :
    U.Valid x m ↔ Bal U.sock m ∧ L.Valid x (m.map p.forget) :=
  ⟨fun h => ⟨h.bal,p.bal_of h.bal,(p.roots_map _).trans h.roots,(p.exposes_map _).mpr h.exposes⟩,
    fun ⟨g,h⟩ => ⟨g,(p.roots_map _).symm.trans h.roots,(p.exposes_map _).mp h.exposes⟩⟩
def cfg (u : U.Cfg x) : L.Cfg x := ⟨_,(p.valid_iff.mp u.valid).2⟩
@[simp] lemma rows_cfg (u : U.Cfg x) : (p.cfg u).rows = u.rows.map p.forget := rfl
end Proj

end SumProductProof.Knit

end

