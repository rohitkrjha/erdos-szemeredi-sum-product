import CrossingProof.FullAcceptance

/- Chapter 8. §8.7. The final configuration map is bijective on the accepted compression terms. Its signed sum is the entire simultaneous replacement value at each external input. -/
set_option autoImplicit false
set_option maxHeartbeats 1760000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)


abbrev Run (x : s.Input) := Σ p : B.Selected x, S.Pack p.val
variable [s.Ample] {x : s.Input}

def admitRun (z : S.Run x) := S.accepts z.2

def realize (z : {u : S.Run x // S.admitRun u}) : S.output.Config x :=
  ⟨S.packet z.val.2,(S.valid_iff z.val.2).mpr ⟨z.val.1.property,z.property⟩⟩

lemma reversible (x : s.Input) : Function.Bijective (S.realize (x:=x)) := by
  constructor
  · rintro ⟨⟨p,a⟩,e⟩ ⟨⟨q,b⟩,g⟩ h
    have f : S.packet a = S.packet b := congrArg Subtype.val h
    have d : p = q := Subtype.ext (S.profile_identified a b f)
    subst q
    have eq := S.packet_inj f
    subst b
    rfl
  intro m
  have g : S.tests.holds m.val x := m.property.charges
  rw [tests,Columns.both] at g
  obtain ⟨p,a,r⟩ := S.read_packet _ _ g.1
  have h := (S.valid_iff (x:=x) a).mp (by rw [r]; exact m.property)
  exact ⟨⟨⟨⟨p,h.1⟩,a⟩,h.2⟩,Subtype.ext r⟩

lemma identity (x : s.Input) : S.output.val x = S.result x := by
  let := Fintype.ofFinite (B.Selected x)
  let g (z : S.Run x) := (2:ℝ)^S.power z.2 * S.factor z.2
  have e := First.accepted_sum (S.output.configs x).1
    S.admitRun S.realize g (fun m => S.output.term m.val) (S.reversible x) (fun u => S.term _)
  let f (z : S.Run x) := if S.admitRun z then g z else 0
  refine e.trans ((Fintype.sum_sigma f).trans ?_)
  rw [result,finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact First.Annotation.vary_sum (fun a => if_congr Iff.rfl rfl rfl)

lemma near (x : s.Input) : Near (1/4) (B.A.val x) (S.output.val x) := by
  rw [S.identity]
  exact S.approximate x

end SumProductProof.Second.Stage

end

