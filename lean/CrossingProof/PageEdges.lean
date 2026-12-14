import CrossingProof.PageLabels

/- Chapter 8. §8.6. On the joined array each internal connection matches the original socket. An external connection joins two fixed ports on the panels, with equal bit and pin. -/
set_option autoImplicit false
set_option maxHeartbeats 1510000
noncomputable section
open Classical
namespace SumProductProof.First.Library.Pages

open Map
variable {s : Scale} {B : Library s} {x : s.Input} {t : B.Job x} (P : B.Pages t)

lemma inside (p d) (h : d ∉ Set.range (P.plug p)) :
    B.Link (onDart P.row (embedDart p d)) (onDart P.row (P.graph.flip (embedDart p d))) := by
  rw [P.stay p d h]
  refine .inl ⟨⟨P.matched p d,?_⟩,rfl⟩
  rintro ⟨a,j,k⟩
  exact h ⟨(a,j),((P.at_wire p d a j).mp k).symm⟩

lemma outside (p a j) :
    let d := embedDart (V:=P.V) p (P.plug p (a,j))
    B.Link (onDart P.row d) (onDart P.row (P.graph.flip d)) := by
  dsimp only
  rw [P.flip]
  have pair := P.matched p (P.plug p (a,j))
  rw [P.plug_free] at pair
  refine .inr ⟨a,⟨pair,?_,j,(P.at_wire _ _ _ _).mpr rfl,(P.at_wire _ _ _ _).mpr rfl⟩,rfl,rfl⟩
  exact (P.bit p a j).trans ((t.1.2.property p a j).trans (P.bit _ _ _).symm)

lemma lays : B.Layout P.graph P.row := by
  have edges : ∀ d, B.Link (onDart P.row d) (onDart P.row (P.graph.flip d)) := by
    refine stub_cases P.plug ?_ P.inside
    rintro ⟨p,a,j⟩
    exact P.outside p a j
  exact fun v => ⟨P.read v,fun i => edges (v,i)⟩

lemma fixed (p : s.pid) (d : Dart (P.V p)) (q : s.pid) (e : Dart (P.V q))
    (h : B.Link (onDart P.row (embedDart p d)) (onDart P.row (embedDart q e))) :
    P.graph.flip (embedDart p d) = embedDart q e := by
  rcases h with ⟨⟨eq,off⟩,same⟩|⟨a,⟨_,_,j,u,v⟩,source,_⟩
  · have hq : q = p := congrArg Prod.fst same
    subst q
    have hd : d ∉ Set.range (P.plug p) := by
      rintro ⟨⟨a,j⟩,rfl⟩
      exact off ⟨a,j,(P.at_wire _ _ _ _).mpr rfl⟩
    rw [P.stay p d hd]
    exact congrArg (embedDart p) (P.faithful p ((P.matched p d).trans eq.symm))
  · change q = s.neighbor p a at source
    subst q
    rw [(P.at_wire p d a j).mp u,(P.at_wire _ e a j.rev).mp v]
    exact P.flip p a j

lemma unique (H : Map (Sigma P.V)) (g : B.Layout H P.row) : H = P.graph := by
  apply Map.ext
  funext d
  have link : B.Link (onDart P.row d) (onDart P.row (H.flip d)) := (g d.1).2 d.2
  exact (P.fixed d.1.1 (d.1.2,d.2) (H.flip d).1.1 ((H.flip d).1.2,(H.flip d).2) link).symm

end SumProductProof.First.Library.Pages

end

