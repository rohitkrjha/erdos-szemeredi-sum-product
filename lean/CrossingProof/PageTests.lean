import CrossingProof.CheckHeaders
import CrossingProof.StampColumns

/- Chapter 8. §8.7. The five separate families of matching and uniqueness tests recover exactly the full page and record conditions. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Columns

abbrev Interior := B.A.Key ⊕ ((Bool × B.Place) ⊕ ((Bool × B.Stamp) ⊕
  ((Bool × B.Message) ⊕ Socket S.Color)))

def inside : Columns s S.Row S.Interior :=
  S.headerCols.plus (S.chainCols.plus (S.rootCols.plus (S.bitCols.plus S.colorCols)))

lemma inside_iff (h l t) (x : s.Input) :
    S.inside.holds (S.rows h l t) x ↔ B.PageChecks h l ∧ S.Local h l t := by
  simp only [inside,Columns.both,S.header_check,S.chain_check,S.root_check,S.bit_check,S.color_check]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨⟨a,b⟩,e,c,d⟩,fun ⟨⟨a,b⟩,e,c,d⟩ => ⟨a,b,c,d,e⟩⟩

def packet {p : B.Profile} (a : S.Pack p) := S.rows p.headers p.lines (S.tiles a)
lemma packet_ok {p : B.Profile} (a : S.Pack p) (x : s.Input) :
    S.inside.holds (S.packet a) x :=
  (S.inside_iff ..).mpr ⟨p.check_pages,S.tiles_good a⟩

lemma read_packet (m : Multiset S.Row) (x : s.Input) (g : S.inside.holds m x) :
    ∃ p : B.Profile, ∃ a : S.Pack p, S.packet a = m := by
  obtain ⟨h,l,t,rfl⟩ := S.split_three m
  obtain ⟨u,v⟩ := (S.inside_iff ..).mp g
  obtain ⟨p,rfl,rfl⟩ := B.recover_pages u
  obtain ⟨a,rfl⟩ := S.restore v
  exact ⟨p,a,rfl⟩

end SumProductProof.Second.Stage

end

