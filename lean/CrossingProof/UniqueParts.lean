import CrossingProof.AssembleParts

/- Chapter 8. §8.4. A part is exactly the submultiset whose key equals the leader name. This characterizes the full decomposition, even when there are several permitted layouts. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Classical
namespace SumProductProof.Grammar.CutDeck

open Function Window
variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
variable {L : CutDeck b D rate cap}

lemma filter_flat {I : Type} [Finite I] (d : I → L.Desc)
    (h : L.Valid x (flat (Multiset.tab d))) (i : I) :
    (flat (Multiset.tab d)).filter (fun r => L.part r = (d i).layout.id) = (d i).rows := by
  let P (v : Vert (windows d)) := L.part (present d v) = (d i).layout.id
  let label (u : (d i).W.V) : Subtype P := ⟨⟨i,u⟩,(d i).layout.part u⟩
  have b : Bijective label := by
    constructor
    · intro u v e
      have l := congrArg Subtype.val e
      exact eq_of_heq (Sigma.mk.inj l).2
    rintro ⟨⟨j,v⟩,a⟩
    have e : j = i := id_injective d h (((d j).layout.part v).symm.trans a)
    subst j
    exact ⟨v,rfl⟩
  rw [← tab_present, Multiset.filter_tab, ← (d i).tab_row]
  exact (Multiset.tab_eq_iff.mpr ⟨Equiv.ofBijective label b,fun _ => rfl⟩).symm

lemma mem_flat {p : Multiset L.Desc} (h : L.Valid x (flat p)) (r : L.Desc) :
    r ∈ p ↔ (flat p).filter (fun a => L.part a = r.layout.id) = r.rows := by
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  rw [Multiset.mem_tab]
  constructor
  · rintro ⟨i,rfl⟩
    exact filter_flat d h i
  intro e
  let v : r.W.V := ofNonempty
  have a : r.row v ∈ r.rows := by rw [← r.tab_row]; exact Multiset.mem_tab.mpr ⟨_,rfl⟩
  rw [← e,Multiset.mem_filter,← tab_present,Multiset.mem_tab] at a
  obtain ⟨⟨⟨i,u⟩,g⟩,b⟩ := a
  have t := ((d i).layout.part u).symm.trans ((congrArg L.part g).trans b)
  refine ⟨i,Desc.ext ?_⟩
  rw [← filter_flat d h i,t,e]

lemma nodup {p : Multiset L.Desc} (h : L.Valid x (flat p)) : p.Nodup := by
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  exact Multiset.nodup_tab.mpr (desc_injective d h)

lemma unique {p q : Multiset L.Desc} (h : L.Valid x (flat p)) (e : flat p = flat q) : p = q := by
  have g : L.Valid x (flat q) := e ▸ h
  rw [Multiset.Nodup.ext (nodup h) (nodup g)]
  exact fun r => (mem_flat h r).trans (by rw [mem_flat g,e])

end SumProductProof.Grammar.CutDeck

end

