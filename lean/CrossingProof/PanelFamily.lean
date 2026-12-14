import CrossingProof.LocalLinks
import CrossingProof.JoinReach

/- Chapter 8. §8.6. Choose a finite tabulation and matching separately for each of the processor multisets. The wiring connects the roots in reverse order on the adjacent panel. -/
set_option autoImplicit false
set_option maxHeartbeats 1490000
noncomputable section
open Classical
namespace SumProductProof.First.Library

variable {s : Scale} (B : Library s) {x : s.Input}

open Map
structure Pages (t : B.Job x) where
  V : s.pid → Type
  [fin : ∀ p, Finite (V p)]
  face : ∀ p, V p → B.L.R
  G : ∀ p, Map (V p)
  tab : ∀ p, Multiset.tab (face p) = (t.2 p).rows
  matched : ∀ p, (G p).Match (onPorts B.L.sock (face p))
attribute [instance] Pages.fin

lemma pages (t : B.Job x) : Nonempty (B.Pages t) := by
  choose V fin f eq using fun p => Multiset.exists_tab (t.2 p).rows
  let _ := fin
  choose G m using fun p => (t.2 p).valid.exists_match (eq p)
  exact ⟨V,f,G,eq,m⟩

abbrev ChannelEnd (s : Scale) := Fin s.L × Fin s.n
abbrev BandEnd (s : Scale) := Σ _ : s.pid, ChannelEnd s
def mate (d : BandEnd s) : BandEnd s :=
  ⟨s.neighbor d.1 d.2.1,d.2.1,d.2.2.rev⟩

lemma mate_involutive : Function.Involutive (mate (s:=s)) := by
  rintro ⟨p,a,j⟩
  simp [mate,s.neighbor_neighbor]

namespace Pages
variable {B} {t : B.Job x} (P : B.Pages t)

lemma faithful (p) : Function.Injective (onPorts B.L.sock (P.face p)) :=
  (t.2 p).valid.sock_inj (P.tab p)
lemma disk (p) : (P.G p).Panel (B.L.terminal ∘ P.face p) :=
  ((t.2 p).valid.sound (P.tab p) (P.matched p)).2
def plug (p) (c : ChannelEnd s) : Dart (P.V p) := ((P.disk p).root (s.socket c.1 c.2),0)

lemma plug_inj (p) : Function.Injective (P.plug p) := by
  intro a b h
  exact Prod.ext_iff.mpr (socket_inj ((P.disk p).root_injective (congrArg Prod.fst h)))

lemma plug_free (p d) : (P.G p).flip (P.plug p d) = P.plug p d := (P.disk p).flip_root _

def graph := Map.join P.G P.plug P.plug_inj P.plug_free mate mate_involutive

lemma flip (p a j) :
    P.graph.flip (embedDart p (P.plug p (a,j))) =
      embedDart (s.neighbor p a) (P.plug (s.neighbor p a) (a,j.rev)) :=
  join_flip_stub P.G P.plug P.plug_inj P.plug_free mate mate_involutive ⟨p,a,j⟩

lemma stay (p d) (h : d ∉ Set.range (P.plug p)) :
    P.graph.flip (embedDart p d) = embedDart p ((P.G p).flip d) :=
  join_flip_other P.G P.plug _ _ mate _ p d h

lemma connected : P.graph.Preconn := by
  intro u v
  apply (join_reach_iff P.G P.plug P.plug_inj P.plug_free mate mate_involutive
    (fun p => (P.disk p).preconn) u v).mpr
  exact s.neighbor_induct (P:=WiringReach mate u.1) u.1 .refl
    (fun _ i e => .tail e ⟨(i,⟨0,s.B_pos peak⟩),rfl⟩) v.1

end Pages

end SumProductProof.First.Library

end

