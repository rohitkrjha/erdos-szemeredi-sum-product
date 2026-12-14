import CrossingProof.ChainFill

/- Chapter 8. §8.7. Attach packet fields to the unique header for their key. The resulting finite set is a profile with exactly the supplied multisets of header and packet rows. -/
set_option autoImplicit false
set_option maxHeartbeats 1710000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

open Multiset

lemma recover_pages {h : Multiset B.Mark} {l : Multiset B.Line} (t : B.PageChecks h l) :
    ∃ p : B.Profile, p.headers = h ∧ p.lines = l := by
  obtain ⟨I,_,f,rfl⟩ := exists_tab h
  obtain ⟨w,rfl⟩ := B.fill_chain f l t
  have a := t.1
  rw [HeadersOk,map_tab,nodup_tab] at a
  let z (i : I) : B.A.Key × B.Job :=
    ((f i).1.1,⟨(f i).1.2,(f i).2,w i⟩)
  let data := Finset.univ.image z
  have inj : Set.InjOn Prod.fst (↑data : Set (B.A.Key × B.Job)) := by
    intro x hx y hy eq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg z (a eq)
  let p : B.Profile := ⟨data,inj⟩
  let idp (i : I) : p.Used := ⟨z i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have bij : Function.Bijective idp := by
    refine ⟨fun _ _ e => a (congrArg p.key e),?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨i,rfl⟩
  let e := Equiv.ofBijective idp bij
  refine ⟨p,?_,?_⟩
  · exact (tab_reindex e (fun j => B.mark (p.key j) (p.item j))).symm
  exact (e.sum_comp (fun j => tab (B.line (p.key j) (p.item j)))).symm

lemma pages_unique {p q : B.Profile} (e : p.headers = q.headers) (d : p.lines = q.lines) : p = q :=
  Profile.pages_inj (by rw [p.pages_eq,q.pages_eq,e,d])

end SumProductProof.Second.Book

end

