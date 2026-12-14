import CrossingProof.PanelKeys
import CrossingProof.FaceRank

/- Chapter 8. §8.3. Translate the cut-face Euler test into statements solely about the given terminal function and the rotation of the input graph. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Classical
namespace SumProductProof.PanelChecker

open Function SumProductProof.Map SumProductProof.Map.Euler
variable {M b : ℕ} {V : Type}
variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name)
local notation "R" => runs G t name hi

lemma panel_iff [Fintype V] [NeZero b] (hr : ∃! v, t v = some 0) (hg : G.Preconn) :
    G.Panel t ↔ (∀ v, t v ≠ none → G.flip (v,0) = (v,0)) ∧ CountEq G R ∧ (R).Ordered := by
  have disk (each : ∀ i, ∃! v, t v = some i)
      (st : ∀ v, t v ≠ none → G.flip (v,0) = (v,0))
      (f : Fin b → V) (hf : ∀ i, t (f i) = some i) :
      G.Disk (List.ofFn fun i => (f i,0)) ↔ CountEq G R ∧ (R).Ordered := by
    have inj : Injective f :=
      fun i j e => Option.some.inj (by rw [← hf i,← hf j,e])
    let N : Net V b := ⟨G,fun i => (f i,0),
      fun _ _ e => inj (congrArg Prod.fst e),fun i => st _ (by simp [hf]),hg⟩
    apply N.criterion_local R rfl
    rintro ⟨v,p⟩ i
    rw [mark_eq]
    change _ ↔ (v,p) = (f i,(0 : Port))
    rw [Prod.mk.injEq]
    exact ⟨fun ⟨a,h⟩ => ⟨(each i).unique h (hf i),a⟩,by rintro ⟨rfl,rfl⟩; exact ⟨rfl,hf i⟩⟩
  constructor
  · intro h
    exact ⟨h.stub,(disk h.each h.stub _ h.terminal_root).mp h.disk⟩
  rintro ⟨st,num,ord⟩
  have every (i) := (each_iff G t name hi i).mp (ord.each ((each_iff G t name hi 0).mpr hr) i)
  exact ⟨hg,every,st,fun f hf => (disk every st f hf).mpr ⟨num,ord⟩⟩

end SumProductProof.PanelChecker

end

