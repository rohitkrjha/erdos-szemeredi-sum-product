import CrossingProof.PruneMinor
import CrossingProof.MinorArea

/- Chapter 8. §8.3. The simple minor estimate used in the merger proof, including disconnected graphs, low-degree vertices, loops and parallel edges. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map

open Minor Finset
variable {V I : Type} [Finite V] [Fintype I] {k : ℕ} {G : Map V}

omit [Finite V] in
lemma count_rows (p : V → I) {s : Finset I} (R : Rows s)
    (hits : ∀ i j, j ∈ R.l i ↔ (i,j) ∈ G.arcs p s) :
    Fintype.card R.D = (G.arcs p s).card := by
  let f (d : R.D) : G.arcs p s := ⟨(d.1,R.tip d),(hits ..).mp (R.listed d)⟩
  have inj : Function.Injective f := fun d e h => R.unique
      (congrArg (fun x => x.val.1) h) (congrArg (fun x => x.val.2) h)
  have sur : Function.Surjective f := by
    rintro ⟨⟨i,j⟩,h⟩
    obtain ⟨a,rfl⟩ := List.mem_iff_get.mp ((hits i j).mpr h)
    exact ⟨⟨i,a⟩,rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)).trans (Fintype.card_coe _)

theorem Limited.arcs_le (h : G.Limited k) (p : V → I) (hp : G.Part p) (s : Finset I) :
    (G.arcs p s).card ≤ 6*(s.card+k) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨l,nd,hit,low⟩ := contraction h p hp s
    let R : Rows s := {
      l := l
      nod := nd
      internal := fun i j g => ((G.mem_arcs p ..).mp ((hit i j).mp g)).1
      simple := fun i g => ((G.mem_arcs p ..).mp ((hit i i).mp g)).2.2.1 rfl
      sym := fun i j g => (hit j i).mpr (G.arc_swap p ((hit i j).mp g))
    }
    by_cases small : ∀ i ∈ s, 2 ≤ (l i).length
    · rw [← count_rows p R hit]
      exact R.count small low
    push Not at small
    obtain ⟨i,hi,thin⟩ := small
    obtain ⟨j,u⟩ := G.little_neighbor _ _ (hit i) (not_le.mpr thin)
    have less := ih (s.erase i) (erase_ssubset hi)
    have e := G.arc_erase p u
    rw [card_erase_of_mem hi] at less
    have := card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
    omega

theorem Limited.sparse (h : G.Limited k) : G.Sparse k := by
  intro J _ p hp s
  let _ := Fintype.ofFinite J
  have b := h.arcs_le p hp s
  omega

end SumProductProof.Map

end

