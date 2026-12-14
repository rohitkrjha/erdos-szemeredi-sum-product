import CrossingProof.PageRows

/- Chapter 8. §8.7. Membership of a header determines its stamp and fields. Reading any packet at that stamp and index recovers the corresponding block. -/
set_option autoImplicit false
set_option maxHeartbeats 1770000
noncomputable section
open Classical
namespace SumProductProof.Second.Book.Profile

variable {s : Scale} {B : Book s} (p : B.Profile)

lemma has_mark (a : B.Mark) :
    Sum.inl a ∈ p.pages ↔ ∃ i, a = B.mark (p.key i) (p.item i) := by
  simp only [pages,Multiset.mem_sum,Finset.mem_univ,true_and,Multiset.mem_add,
    Multiset.mem_singleton,Sum.inl.injEq,Multiset.mem_tab,reduceCtorEq,
    exists_false,or_false]

lemma has_line (r : B.Line) :
    Sum.inr r ∈ p.pages ↔ ∃ i t, r = B.line (p.key i) (p.item i) t := by
  simp only [pages,Multiset.mem_sum,Finset.mem_univ,true_and,Multiset.mem_add,
    Multiset.mem_singleton,Sum.inr.injEq,Multiset.mem_tab,reduceCtorEq,
    false_or]
  exact exists_congr fun _ => exists_congr fun _ => eq_comm

lemma read_line (i : p.Used) (t : Fin (p.len i).val) (b : B.Block)
    (h : Sum.inr ((p.key i,⟨p.len i,t⟩),b) ∈ p.pages) : b = p.packets i t := by
  obtain ⟨j,r,e⟩ := (p.has_line _).mp h
  have g : p.key i = p.key j := congrArg (fun u : B.Line => u.1.1) e
  have f := p.distinct g
  subst j
  have u : t = r := by
    have z : (⟨p.len i,t⟩ : Pos s) = ⟨p.len i,r⟩ := congrArg (fun x : B.Line => x.1.2) e
    exact eq_of_heq (Sigma.mk.inj z).2
  subst r
  exact congrArg Prod.snd e

end SumProductProof.Second.Book.Profile

end

