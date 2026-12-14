import CrossingProof.TileRules

/- Chapter 8. §8.6. Horizontal and vertical consistency propagate independently. Reading the first row and column therefore recovers every state, even on a one-row array. -/
set_option autoImplicit false
set_option maxHeartbeats 1610000
noncomputable section
open Classical
namespace SumProductProof.First.Display

open CircuitBook
variable {α : Type} {n m q b : ℕ} {c : Codec α} {lab : α → Fin b → Bool} {wt : α → ℤ}
    (d : Display c lab wt (m+1) q) (r : Fin (n+1) ≃ Link c.idx (m+1))

abbrev Fill := ∀ v, d.Tile r v

def runs (a : α) : d.Fill r :=
  fun p => ⟨(d.line a (r p.1),d.column a p.2),d.valid_cell a _ _⟩

def joined (f : d.Fill r) : Prop :=
  (network n m).Match (LocalRule.messages (d.table r) f)

lemma inject : Function.Injective (d.runs r) := by
  intro a a' e
  apply d.line_inj
  funext i
  obtain ⟨k,rfl⟩ := r.surjective i
  exact congrArg (fun z => z.val.1) (congrFun e (k,0))

lemma runs_join (a : α) : d.joined r (d.runs r a) := by
  rintro ⟨⟨i,j⟩,p⟩
  rw [network_flip]
  fin_cases p
  · cases i using Fin.cases <;> simp only [Fin.reduceFinMk,north0,north] <;> rfl
  · cases j using Fin.lastCases <;> simp only [Fin.reduceFinMk,east0,east] <;> rfl
  · cases i using Fin.lastCases <;> simp only [Fin.reduceFinMk,south0,south] <;> rfl
  · cases j using Fin.cases <;> simp only [Fin.reduceFinMk,west0,west] <;> rfl

lemma unique_run (f : d.Fill r) (h : d.joined r f) : f ∈ Set.range (d.runs r) := by
  let u (i) := (f (r.symm i,0)).val.1
  let v (j) := (f (0,j)).val.2
  have horiz (i j) : (f (i,j)).val.1 = u (r i) := by
    induction j using Fin.induction with
    | zero => exact congrArg (fun k => (f (k,0)).val.1) (r.symm_apply_apply i).symm
    | succ j ih =>
      have step := h ((i,j.castSucc),1)
      rw [network_flip,east] at step
      exact (code_injective (congrArg Prod.fst step)).trans ih
  have vert (i j) : (f (i,j)).val.2 = v j := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have step := h ((i.castSucc,j),2)
      rw [network_flip,south] at step
      exact (code_injective (congrArg Prod.fst step)).trans ih
  have each (i j) : d.cell i j (u i) (v j) := by
    obtain ⟨i,rfl⟩ := r.surjective i
    rw [← horiz i j,← vert i j]
    exact (f (i,j)).property
  obtain ⟨a,ha,hb⟩ := d.recover u v each
  refine ⟨a,funext fun (i,j) => Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact (congrFun ha _).trans (horiz i j).symm
  · exact (congrFun hb _).trans (vert i j).symm

end SumProductProof.First.Display

end

