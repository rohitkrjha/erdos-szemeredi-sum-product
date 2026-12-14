import CrossingProof.StampedRows
import CrossingProof.CubePaths
import CrossingProof.Neighbors

/- Chapter 8. §8.6. The local tests look at just two stamped ports at a time. Cable positions are read only from their two terminal records. -/
set_option autoImplicit false
set_option maxHeartbeats 1490000
noncomputable section
open Classical
namespace SumProductProof.First.Library

variable {s : Scale} (B : Library s) {x : s.Input}

def Reads (r : B.Row) :=
  ∀ i, B.L.terminal r.2 = some (s.slotH i) → B.L.bit r.2 = s.stamp r.1 i

def wire (v : Dart B.L.R) (a : Fin s.L) (j : Fin s.n) :=
  v.2 = 0 ∧ B.L.terminal v.1 = some (s.socket a j)

def joinable (v w : Dart B.L.R) :=
  B.L.sock w.1 w.2 = (B.L.sock v.1 v.2).swap

def inner (v w : Dart B.L.R) := B.joinable v w ∧ ¬ ∃ a j, B.wire v a j

def outer (v w : Dart B.L.R) (a : Fin s.L) :=
  B.joinable v v ∧ B.L.bit v.1 = B.L.bit w.1 ∧ ∃ j, B.wire v a j ∧ B.wire w a j.rev

abbrev strip (d : Dart B.Row) : Dart B.L.R := (d.1.2,d.2)
def Link (d e : Dart B.Row) :=
  (B.inner (B.strip d) (B.strip e) ∧ e.1.1 = d.1.1) ∨
    ∃ a, B.outer (B.strip d) (B.strip e) a ∧
      e.1.1.1 = s.neighbor d.1.1.1 a ∧ e.1.1.2.2 = d.1.1.2.2

def check (e : Env B.Row) :=
  B.Reads e.self ∧ ∀ i, B.Link (e.self,i) (e.nbr i)

def Layout {V : Type} (G : Map V) (f : V → B.Row) :=
  ∀ v, B.check (G.env f v)

lemma socket_inj {i k : Fin s.L} {j l : Fin s.n} (e : s.socket i j = s.socket k l) :
    i = k ∧ j = l := by
  have eq := congrArg Fin.val e
  have h : (i,j) = (k,l) := finProdFinEquiv.injective (Fin.ext (Nat.add_left_cancel eq))
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

lemma neither (p : s.pid) (i : Fin s.L) : s.neighbor p i ≠ p := by
  intro h
  have k := congrFun h i
  simp [Scale.neighbor] at k

variable {B} {d e : Dart B.Row}
lemma Link.across {i j} (h : B.Link d e) (k : B.wire (B.strip d) i j) :
    B.wire (B.strip e) i j.rev ∧ B.L.bit d.1.2 = B.L.bit e.1.2 ∧
      e.1.1.1 = s.neighbor d.1.1.1 i ∧ e.1.1.2.2 = d.1.1.2.2 := by
  rcases h with ⟨⟨_,a⟩,_⟩ | ⟨a,⟨_,b,t,q,z⟩,p,r⟩
  · exact (a ⟨i,j,k⟩).elim
  obtain ⟨rfl,rfl⟩ := socket_inj (Option.some.inj (k.2.symm.trans q.2))
  exact ⟨z,b,p,r⟩

end SumProductProof.First.Library

end

