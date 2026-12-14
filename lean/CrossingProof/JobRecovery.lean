import CrossingProof.RecoveredCall

/- Chapter 8. §8.6. Recover the invocation in each panel and reassemble the original multiset. This argument retains multiplicity before using the uniqueness of socket names. -/
set_option autoImplicit false
set_option maxHeartbeats 1580000
noncomputable section
open Classical
namespace SumProductProof.First.Library.Trace

variable {s : Scale} {B : Library s} {x : s.Input} {V : Type} [Finite V] (t : B.Trace x V)

lemma displays (p) (v : t.Part p) (i) (h : B.L.terminal (t.tile p v) = some i) :
    B.L.bit (t.tile p v) = s.words x t.setting p i := by
  rw [Scale.words]
  rcases s.split_ports i with ⟨k,rfl⟩|⟨a,j,rfl⟩
  · rw [s.at_head]
    have e : (t.f v.val).1 = (s.atNode x t.setting p).1 := t.stamp_eq p v
    exact ((t.links v.val).1 k h).trans (congrArg (s.stamp · k) e)
  rw [s.at_socket]
  exact t.bits_eq p _ v h

def job : B.Job x := ⟨t.setting,fun p => ⟨Multiset.tab (t.tile p),
  ⟨bal_tab.mpr ⟨_,t.matched p⟩,t.one p,Knit.exposes_tab.mpr (t.displays p)⟩⟩⟩

def split : Sigma t.Part ≃ V where
  toFun u := u.2.val
  invFun v := ⟨(t.f v).1.1,⟨v,rfl⟩⟩
  left_inv := by rintro ⟨p,⟨v,rfl⟩⟩; rfl
  right_inv _ := rfl

lemma recovered : B.rows t.job = Multiset.tab t.f := by
  rw [← Multiset.tab_reindex t.split t.f,Multiset.tab_sigma,Multiset.sum_tab,rows]
  apply Finset.sum_congr rfl
  intro p _
  change (Multiset.tab (t.tile p)).map (Prod.mk (head x t.setting p)) = _
  rw [Multiset.map_tab]
  exact congrArg Multiset.tab (funext fun v => Prod.ext (t.stamp_eq p v).symm rfl)

end SumProductProof.First.Library.Trace

end

