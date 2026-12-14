import CrossingProof.ExposedPorts

/- Chapter 8. §8.2. Separate the state choices at a join and sum over the common message. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch.Network.Joint

variable {V W : Type} {A : Network V} {B : Network W} {l r : List (Dart V)}
    {p : Dart V} {q : Dart W} {t : List (Dart W)} (j : Joint A B l p r q t)

def split : j.graft.States ≃ A.States × B.States := Equiv.sumPiEquivProdPi _

lemma msg_left (s) : j.graft.msg s ∘ left = A.msg (j.split s).1 := rfl
lemma msg_right (s) : j.graft.msg s ∘ right = B.msg (j.split s).2 := rfl

lemma weight_eq [Finite V] [Finite W] (s) :
    j.graft.weight s = A.weight (j.split s).1 * B.weight (j.split s).2 := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  simp only [weight,finprod_eq_prod_of_fintype,Fintype.prod_sum_type]
  rfl

lemma legal (s) {x y : List Signal} (hx : x.length = l.length) (hy : y.length = t.length)
    (z : List Signal) :
    j.graft.Legal j.legs s (x++y++z) ↔
      A.Legal (l++p::r) (j.split s).1 (x++(B.msg (j.split s).2 q).swap::z) ∧
      B.Legal (q::t) (j.split s).2 (B.msg (j.split s).2 q :: y) := by
  let a := A.msg (j.split s).1
  let b := B.msg (j.split s).2
  have m := j.compatible (j.graft.msg s) Prod.swap_swap
  have c : j.legs.map (j.graft.msg s) = x++y++z ↔
      l.map a = x ∧ t.map b = y ∧ r.map a = z := by
    simp only [legs,List.map_append,List.map_map,j.msg_left,j.msg_right]
    constructor
    · intro e
      obtain ⟨e₁,e₂⟩ := List.append_inj e (by simp [hx,hy])
      exact ⟨(List.append_inj e₁ (by simp [hx])).1,(List.append_inj e₁ (by simp [hx])).2,e₂⟩
    rintro ⟨rfl,rfl,rfl⟩;rfl
  constructor
  · intro h
    obtain ⟨ha,hb,e⟩ := m.mp h.flip
    obtain ⟨rfl,rfl,rfl⟩ := c.mp h.boundary
    refine ⟨⟨ha,?_⟩,⟨hb,rfl⟩⟩
    change (l++p::r).map a = l.map a ++ (b q).swap::r.map a
    rw [List.map_append,List.map_cons,show a p = (b q).swap from e]
  rintro ⟨⟨ha,ea⟩,⟨hb,eb⟩⟩
  rw [List.map_append,List.map_cons] at ea
  obtain ⟨s₁,s₂⟩ := List.append_inj ea (by simp [hx])
  obtain ⟨e,s₃⟩ := List.cons.inj s₂
  exact ⟨m.mpr ⟨ha,hb,e⟩,c.mpr ⟨s₁,(List.cons.inj eb).2,s₃⟩⟩

lemma eval_graft [Finite V] [Finite W] {I : Type} [Fintype I]
    (label : I → Signal) (inj : Function.Injective label)
    (hb : ∀ s, B.msg s q ∈ Set.range label)
    {x y : List Signal} (hx : x.length = l.length) (hy : y.length = t.length)
    (z : List Signal) :
    j.graft.eval j.legs (x++y++z) =
      ∑ i, A.eval (l++p::r) (x++(label i).swap::z) * B.eval (q::t) (label i::y) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite A.States
  let _ := Fintype.ofFinite B.States
  let _ := Fintype.ofFinite j.graft.States
  simp only [eval,finsum_eq_sum_of_fintype,Finset.sum_mul_sum,← Fintype.sum_prod_type']
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Fintype.sum_equiv j.split
  intro s
  obtain ⟨i,hi⟩ := hb (j.split s).2
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [hi,j.legal s hx hy z,j.weight_eq]
    simp only [ite_mul,mul_ite,mul_zero,zero_mul,← ite_and,and_comm]
  intro k _ hk
  have e : ¬ B.Legal (q::t) (j.split s).2 (label k::y) :=
    fun g => hk (inj ((List.cons.inj g.boundary).1.symm.trans hi.symm))
  rw [ite_eq_right e,mul_zero]

end SumProductProof.Patch.Network.Joint

end

